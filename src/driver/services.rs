//! Invocation-local compiler services for the ordinary source library /meta.
//! Only input-relative ranges and fresh spellings issued to this invocation
//! can be used as origins. Compiler file IDs never cross the boundary.
mod schema;
mod snapshot;
mod tokens;

use crate::diagnostic::{Diagnostic, DiagnosticCode, SyntaxCode};
use crate::frontend::parser::Category;
use crate::ids::Span;
use crate::runtime::HostServices;
use std::collections::BTreeSet;
use std::ops::Range;

pub(super) const MAX_PACKET: usize = 1 << 20;
const MAX_TRAFFIC: usize = 16 * MAX_PACKET;
const MAX_ITEMS: usize = 4096;
const MAX_DIAGNOSTICS: usize = 64;
// Beyond the input packet limit. This origin refers to a complete fresh name.
const FRESH_ORIGIN: usize = u32::MAX as usize;

#[derive(Clone, Debug, Default)]
pub(super) struct Fragment {
    pub text: String,
    // None marks a validated fresh name. Other generated text has no entry.
    pub origins: Vec<(Range<usize>, Option<Span>)>,
}

#[derive(Debug)]
pub(super) struct Expansion {
    pub primary: Option<Fragment>,
    pub items: Vec<Fragment>,
}

pub(super) struct Services {
    input: Fragment,
    next_fresh: u64,
    issued: BTreeSet<String>,
    site: Span,
    result: Option<Expansion>,
    diagnostics: Vec<Diagnostic>,
    traffic: usize,
    limit_exceeded: bool,
}

impl Services {
    pub fn new(input: Fragment, next_fresh: u64, site: Span) -> Self {
        Self {
            input,
            next_fresh,
            issued: BTreeSet::new(),
            site,
            result: None,
            diagnostics: Vec::new(),
            traffic: 0,
            limit_exceeded: false,
        }
    }

    pub fn limit_exceeded(&self) -> bool {
        self.limit_exceeded
    }

    fn limit(&mut self, message: impl Into<String>) -> String {
        self.limit_exceeded = true;
        message.into()
    }

    pub fn finish(self) -> Result<(Expansion, u64), Vec<Diagnostic>> {
        if !self.diagnostics.is_empty() {
            return Err(self.diagnostics);
        }
        match self.result {
            Some(result) => Ok((result, self.next_fresh)),
            None => Err(vec![diagnostic(
                "transformation returned without a result",
                self.site,
            )]),
        }
    }

    fn account(&mut self, bytes: usize) -> Result<(), String> {
        if bytes > MAX_PACKET || bytes > MAX_TRAFFIC - self.traffic {
            return Err(self.limit("compiler service byte limit exceeded"));
        }
        self.traffic += bytes;
        Ok(())
    }

    fn expand(&mut self, mut data: &[u8]) -> Result<Expansion, String> {
        let primary = match take(&mut data, 1)? {
            [0] => None,
            [1] => Some(self.input.decode(&mut data, &self.issued)?),
            _ => return Err("invalid primary fragment tag".into()),
        };
        let mut items = Vec::new();
        while !data.is_empty() {
            if items.len() >= MAX_ITEMS {
                return Err(self.limit("too many generated item fragments"));
            }
            items.push(self.input.decode(&mut data, &self.issued)?);
        }
        Ok(Expansion { primary, items })
    }

    fn report(&mut self, mut data: &[u8]) -> Result<(), String> {
        if self.diagnostics.len() >= MAX_DIAGNOSTICS {
            return Err(self.limit("too many transformation diagnostics"));
        }
        let range = word(&mut data)?..word(&mut data)?;
        self.input
            .text
            .get(range.clone())
            .ok_or("invalid diagnostic range")?;
        let span = self
            .input
            .trace(range, 0)
            .next()
            .map_or(self.site, |(_, span)| span);
        self.diagnostics.push(diagnostic(utf8(data)?, span));
        Ok(())
    }
}

impl HostServices for Services {
    fn exchange(&mut self, request: &[u8]) -> Result<Vec<u8>, String> {
        self.account(request.len())?;
        let (&code, data) = request.split_first().ok_or("empty compiler request")?;
        let response = match code {
            0 if data == [1] => {
                self.account(self.input.text.len())?;
                return Ok(self.input.text.as_bytes().to_vec());
            }
            0 => return Err("incompatible /meta SDK protocol version (expected 1)".into()),
            1..=4 => {
                let category = match code {
                    1 => Category::Item,
                    2 => Category::Expr,
                    3 => Category::Type,
                    _ => Category::Pattern,
                };
                snapshot::parse(utf8(data)?, category).map_err(|e| self.limit(e))?
            }
            5 => {
                let prefix = utf8(data)?;
                if !prefix
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    return Err("a fresh name prefix must contain only ASCII letters, digits and underscores".into());
                }
                let name = format!("__{prefix}_{}", self.next_fresh);
                self.next_fresh = self
                    .next_fresh
                    .checked_add(1)
                    .ok_or_else(|| self.limit("fresh name limit exceeded"))?;
                self.issued.insert(name.clone());
                name.into_bytes()
            }
            6 => {
                self.report(data)?;
                Vec::new()
            }
            7 | 8 => {
                if self.result.is_some() {
                    return Err("transformation returned multiple results".into());
                }
                self.result = Some(if code == 7 {
                    self.report(data)?;
                    Expansion {
                        primary: None,
                        items: vec![],
                    }
                } else {
                    self.expand(data)?
                });
                Vec::new()
            }
            9 => tokens::lex(utf8(data)?).map_err(|e| self.limit(e))?,
            _ => return Err("unknown or malformed compiler request".into()),
        };
        self.account(response.len())?;
        Ok(response)
    }
}

impl Fragment {
    // Intersect a slice of the input with existing provenance. Preserve the
    // original location of each intersection when concatenating slices.
    fn trace(
        &self,
        range: Range<usize>,
        offset: usize,
    ) -> impl Iterator<Item = (Range<usize>, Span)> + '_ {
        let first = self.origins.partition_point(|(r, _)| r.end <= range.start);
        self.origins[first..]
            .iter()
            .take_while({
                let end = range.end;
                move |(r, _)| r.start < end
            })
            .filter_map(move |(r, span)| {
                // Intermediate stack outputs acquire real spans before they
                // become the next invocation's input.
                let span = (*span)?;
                let start = r.start.max(range.start);
                let end = r.end.min(range.end);
                if start >= end {
                    return None;
                }
                let target = offset + (start - range.start);
                let source = if span.len() as usize == r.len() {
                    Span::new(
                        span.file,
                        span.start + (start - r.start) as u32,
                        span.start + (end - r.start) as u32,
                    )
                } else {
                    span
                };
                Some((target..target + (end - start), source))
            })
    }

    // A fragment contains its UTF-8 text and zero or more copied slices.
    // Reject forged claims, overlapping origins and offsets inside UTF-8 code points.
    fn decode(&self, data: &mut &[u8], issued: &BTreeSet<String>) -> Result<Fragment, String> {
        let length = word(data)?;
        let text = utf8(take(data, length)?)?;
        let mut origins = Vec::new();
        let mut previous_end = 0;
        for _ in 0..word(data)? {
            let start = word(data)?;
            let end = word(data)?;
            let offset = word(data)?;
            if start < previous_end || start > end {
                return Err("invalid generated fragment origin order".into());
            }
            let slice = text
                .get(start..end)
                .ok_or("invalid generated fragment range")?;
            if offset == FRESH_ORIGIN {
                if !issued.contains(slice) {
                    return Err("unissued fresh identifier".into());
                }
                origins.push((start..end, None));
            } else {
                let range = offset..offset + (end - start);
                if self.text.get(range.clone()) != Some(slice) {
                    return Err("generated text differs from its claimed input range".into());
                }
                origins.extend(self.trace(range, start).map(|(r, s)| (r, Some(s))));
            }
            previous_end = end;
        }
        Ok(Fragment {
            text: text.to_owned(),
            origins,
        })
    }
}

fn diagnostic(message: &str, span: Span) -> Diagnostic {
    Diagnostic::new(
        DiagnosticCode::Syntax(SyntaxCode::UnexpectedToken),
        message,
        span,
    )
}

fn utf8(data: &[u8]) -> Result<&str, String> {
    std::str::from_utf8(data).map_err(|_| "invalid UTF-8 in compiler request".into())
}

fn take<'a>(data: &mut &'a [u8], count: usize) -> Result<&'a [u8], String> {
    data.split_off(..count)
        .ok_or_else(|| "truncated compiler request".into())
}

fn word(data: &mut &[u8]) -> Result<usize, String> {
    Ok(u32::from_le_bytes(take(data, 4)?.try_into().unwrap()) as usize)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::FileId;

    fn services() -> Services {
        let site = Span::new(FileId::from_u32(1), 7, 10);
        Services::new(
            Fragment {
                text: "abc".into(),
                origins: vec![(0..3, Some(site))],
            },
            0,
            site,
        )
    }

    #[test]
    fn expansion_input_negotiates_the_sdk_version() {
        let mut host = services();
        assert_eq!(host.exchange(&[0, 1]).unwrap(), b"abc");
        for packet in [&[0][..], &[0, 2], &[0, 1, 0]] {
            assert!(host
                .exchange(packet)
                .unwrap_err()
                .contains("SDK protocol version"));
        }
    }

    #[test]
    fn fresh_origins_require_a_complete_name_from_the_same_invocation() {
        fn submit(name: &[u8]) -> Vec<u8> {
            let len = name.len() as u32;
            let mut packet = vec![8, 1];
            packet.extend(len.to_le_bytes());
            packet.extend(name);
            for word in [1, 0, len, u32::MAX] {
                packet.extend(word.to_le_bytes());
            }
            packet
        }
        let mut host = services();
        let name = host.exchange(&[5, b't']).unwrap();
        let packet = submit(&name);
        assert!(services().exchange(&packet).is_err());
        assert!(host.exchange(&submit(&name[1..])).is_err());
        host.exchange(&packet).unwrap();
        let result = host.finish().unwrap().0.primary.unwrap();
        assert_eq!(result.origins, [(0..name.len(), None)]);
    }

    #[test]
    fn malformed_packets_and_forged_input_ranges_cannot_submit_a_result() {
        for packet in [
            &[][..],
            &[255],
            &[0],
            &[1, 255],
            &[5, b'.'],
            &[6],
            &[7],
            &[8, 2],
            &[8, 0, 1, 0, 0, 0, 255],
            &[8, 1, 255, 255, 255, 255],
            // Input[0..1] is 'a', not 'x'.
            &[
                8, 1, 1, 0, 0, 0, b'x', 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
            ],
        ] {
            let mut host = services();
            assert!(host.exchange(packet).is_err(), "{packet:?}");
            assert!(!host.limit_exceeded());
            assert!(host.finish().is_err());
        }
    }

    #[test]
    fn requests_are_bounded_and_only_one_result_can_be_submitted() {
        let mut host = services();
        assert!(host.exchange(&vec![0; MAX_PACKET + 1]).is_err());
        assert!(host.limit_exceeded());
        let mut host = services();
        assert!(host.exchange(&[8, 0]).is_ok());
        assert!(host.exchange(&[8, 0]).is_err());
        assert!(!host.limit_exceeded());
    }

    #[test]
    fn service_limits_are_distinct_from_protocol_and_syntax_errors() {
        let mut host = services();
        host.traffic = MAX_TRAFFIC;
        assert!(host.exchange(&[0, 1]).is_err());
        assert!(host.limit_exceeded());

        let mut host = services();
        host.next_fresh = u64::MAX;
        assert!(host.exchange(&[5]).is_err());
        assert!(host.limit_exceeded());

        let mut host = services();
        let mut items = vec![8, 0];
        items.resize(2 + (MAX_ITEMS + 1) * 8, 0);
        assert!(host.exchange(&items).is_err());
        assert!(host.limit_exceeded());

        let mut host = services();
        let report = [6, 0, 0, 0, 0, 0, 0, 0, 0];
        for _ in 0..MAX_DIAGNOSTICS {
            host.exchange(&report).unwrap();
        }
        assert!(host.exchange(&report).is_err());
        assert!(host.limit_exceeded());

        let mut host = services();
        assert_eq!(host.exchange(&[2, b'(']).unwrap()[0], 1);
        assert!(!host.limit_exceeded());
        let nested = format!("\x02{}1{}", "(".repeat(256), ")".repeat(256));
        assert!(host.exchange(nested.as_bytes()).is_err());
        assert!(host.limit_exceeded());
    }
}
