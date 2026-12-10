//! Reduce the generated object's DWARF to the read-only tables used by abort.c.
//! The linker resolves each function-relative address, including in package builds.
use addr2line::{gimli, Context};
use object::{
    elf, macho, write, Architecture, Object, ObjectSection, ObjectSymbol, SectionKind, SymbolScope,
};
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;

#[derive(Clone, Debug)]
struct Relocations(Rc<object::RelocationMap>);

impl gimli::Relocate for Relocations {
    fn relocate_address(&self, offset: usize, value: u64) -> gimli::Result<u64> {
        Ok(self.0.relocate(offset as u64, value))
    }

    fn relocate_offset(&self, offset: usize, value: usize) -> gimli::Result<usize> {
        Ok(self.0.relocate(offset as u64, value as u64) as usize)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Frame {
    name: u32,
    file: u32,
    line: u32,
    column: u32,
    caller: u32,
}

#[derive(Default)]
struct SourceMap {
    strings: Vec<u8>,
    names: BTreeMap<String, u32>,
    // A frame ID is one-based. Zero marks the outermost caller.
    frames: Vec<Frame>,
    frame_ids: BTreeMap<Frame, u32>,
}

impl SourceMap {
    fn string(&mut self, name: &str) -> Result<u32, Box<dyn Error>> {
        if let Some(&offset) = self.names.get(name) {
            return Ok(offset);
        }
        let offset = self.strings.len().try_into()?;
        self.strings.extend_from_slice(name.as_bytes());
        self.strings.push(0);
        self.names.insert(name.to_owned(), offset);
        Ok(offset)
    }

    fn frame(&mut self, frame: Frame) -> Result<u32, Box<dyn Error>> {
        if let Some(&id) = self.frame_ids.get(&frame) {
            return Ok(id);
        }
        self.frames.push(frame);
        let id = self.frames.len().try_into()?;
        self.frame_ids.insert(frame, id);
        Ok(id)
    }
}

struct Range {
    start: u64,
    end: u64,
    frame: u32,
}

fn build(bytes: &[u8]) -> Result<Vec<u8>, Box<dyn Error>> {
    let object = object::File::parse(bytes)?;
    let dwarf = gimli::Dwarf::load(|id| -> Result<_, object::Error> {
        let (bytes, relocations) = match object.section_by_name(id.name()) {
            Some(section) => (section.data()?, section.relocation_map()?),
            None => (&[][..], object::RelocationMap::default()),
        };
        Ok(gimli::RelocateReader::new(
            gimli::EndianSlice::new(bytes, gimli::LittleEndian),
            Relocations(Rc::new(relocations)),
        ))
    })?;
    let context = Context::from_dwarf(dwarf)?;
    let text = object
        .section_by_name(".text")
        .ok_or("missing text section")?;
    let mut functions = BTreeMap::new();
    for symbol in object
        .symbols()
        .filter(|s| s.section_index() == Some(text.index()) && s.is_global())
    {
        functions.insert(symbol.address(), symbol.name()?);
    }

    let mut map = SourceMap::default();
    let mut ranges = BTreeMap::<&str, Vec<Range>>::new();
    for (pc, len, _) in context.find_location_range(text.address(), text.address() + text.size())? {
        let mut stack = context.find_frames(pc).skip_all_loads()?;
        let mut chain = Vec::new();
        while let Some(frame) = stack.next()? {
            let (Some(name), Some(location)) = (frame.function, frame.location) else {
                continue;
            };
            let (Some(file), Some(line)) = (location.file, location.line.filter(|&n| n != 0))
            else {
                continue;
            };
            chain.push(Frame {
                name: map.string(&name.raw_name()?)?,
                file: map.string(file)?,
                line,
                column: location.column.unwrap_or(0),
                caller: 0,
            });
        }
        if chain.is_empty() || len == 0 {
            continue;
        }
        let mut caller = 0;
        for mut frame in chain.into_iter().rev() {
            frame.caller = caller;
            caller = map.frame(frame)?;
        }
        let (&base, &name) = functions
            .range(..=pc)
            .next_back()
            .ok_or("source location has no machine function")?;
        let start = pc - base;
        let rows = ranges.entry(name).or_default();
        if let Some(previous) = rows
            .last_mut()
            .filter(|r| r.end == start && r.frame == caller)
        {
            previous.end += len;
        } else {
            rows.push(Range {
                start,
                end: start + len,
                frame: caller,
            });
        }
    }

    emit(&object, &ranges, &map)
}

fn words(data: &mut Vec<u8>, values: &[u32]) {
    for value in values {
        data.extend(value.to_le_bytes());
    }
}

fn emit(
    input: &object::File<'_>,
    ranges: &BTreeMap<&str, Vec<Range>>,
    map: &SourceMap,
) -> Result<Vec<u8>, Box<dyn Error>> {
    let arch = input.architecture();
    let mut output = write::Object::new(input.format(), arch, input.endianness());
    output.set_mangling(write::Mangling::None);
    let (section, table_name) = match input {
        object::File::MachO64(input) => {
            if let Some(version) = input.build_version()? {
                let mut info = write::MachOBuildVersion::default();
                info.platform = version.platform.get(input.endian());
                info.minos = version.minos.get(input.endian());
                info.sdk = version.sdk.get(input.endian());
                output.set_macho_build_version(info);
            }
            let section = output.add_section(
                b"__TEXT".to_vec(),
                b"__sl_trace".to_vec(),
                SectionKind::ReadOnlyData,
            );
            output.section_mut(section).flags = object::SectionFlags::MachO {
                flags: macho::S_ATTR_NO_DEAD_STRIP,
            };
            (section, "_sl_trace")
        }
        object::File::Elf64(_) if arch == Architecture::X86_64 => {
            output.add_section(Vec::new(), b".note.GNU-stack".to_vec(), SectionKind::Other);
            let section = output.add_section(
                Vec::new(),
                b".rodata.sl_trace".to_vec(),
                SectionKind::ReadOnlyData,
            );
            (section, "sl_trace")
        }
        _ => return Err("unsupported trace table object format".into()),
    };

    // All offsets originate at the section start. The only relocations are the
    // signed code offsets in the function descriptors.
    let mut data = vec![0u8; 16];
    let mut references = Vec::with_capacity(ranges.len());
    let mut first = 0;
    for (&name, function) in ranges {
        references.push((data.len() as u64, name));
        let len = u32::try_from(function.len())?;
        data.extend(0i64.to_le_bytes());
        words(&mut data, &[first, len]);
        first = u32::checked_add(first, len).ok_or("too many backtrace ranges")?;
    }
    let rows = u32::try_from(data.len())?;
    for row in ranges.values().flatten() {
        words(
            &mut data,
            &[row.start.try_into()?, row.end.try_into()?, row.frame],
        );
    }
    let frames = u32::try_from(data.len())?;
    for f in &map.frames {
        words(&mut data, &[f.name, f.file, f.line, f.column, f.caller]);
    }
    let strings = u32::try_from(data.len())?;
    let header = [u32::try_from(ranges.len())?, rows, frames, strings];
    data[..16].copy_from_slice(header.map(u32::to_le_bytes).as_flattened());
    data.extend(&map.strings);
    output.set_section_data(section, data, 8);

    let symbol = |name: &str, kind, section| write::Symbol {
        name: name.as_bytes().into(),
        value: 0,
        size: 0,
        kind,
        scope: SymbolScope::Linkage,
        weak: false,
        section,
        flags: object::SymbolFlags::None,
    };
    let base = output.add_symbol(symbol(
        table_name,
        object::SymbolKind::Data,
        write::SymbolSection::Section(section),
    ));
    // A Mach-O subtractor/unsigned pair encodes function - table at link time.
    // Emit pairs in descending address order, as required by the Darwin linker.
    for (offset, name) in references.into_iter().rev() {
        let function = output.add_symbol(symbol(
            name,
            object::SymbolKind::Text,
            write::SymbolSection::Undefined,
        ));
        if input.format() == object::BinaryFormat::Elf {
            // PC64 computes S + A - P. P is table + offset, so using offset
            // as the addend leaves the function address relative to the table.
            output.add_relocation(
                section,
                write::Relocation {
                    offset,
                    symbol: function,
                    addend: i64::try_from(offset)?,
                    flags: object::RelocationFlags::Elf {
                        r_type: elf::R_X86_64_PC64,
                    },
                },
            )?;
            continue;
        }
        let subtractor = match arch {
            Architecture::Aarch64 => macho::ARM64_RELOC_SUBTRACTOR,
            Architecture::X86_64 => macho::X86_64_RELOC_SUBTRACTOR,
            _ => return Err("unsupported trace table architecture".into()),
        };
        for (target, kind) in [(base, subtractor), (function, 0)] {
            output.add_relocation(
                section,
                write::Relocation {
                    offset,
                    symbol: target,
                    addend: 0,
                    flags: object::RelocationFlags::MachO {
                        r_type: kind,
                        r_pcrel: false,
                        r_length: 3,
                    },
                },
            )?;
        }
    }
    Ok(output.write()?)
}

pub(super) fn write(object: &Path) -> Result<PathBuf, Box<dyn Error>> {
    let table = object.with_extension("trace.o");
    fs::write(&table, build(&fs::read(object)?)?)?;
    Ok(table)
}
