//! Preserve module identity and source names for editor queries. The qualified
//! names used by the registry are local to one compilation root.

use super::*;
use crate::ids::FileId;

/// An interface's defining module and unqualified name. Built-in interfaces
/// use FileId::INVALID because the compiler embeds their declarations.
type Interface = (FileId, String);

#[derive(Debug, Default)]
pub struct Navigation {
    /// The final identifier of each positive implementation path.
    pub implementations: BTreeMap<Interface, BTreeSet<Span>>,
    /// Required operations and markers after expanding aliases and removals.
    pub members: BTreeMap<Interface, BTreeSet<Interface>>,
    /// Source references that select an implementation without specialization.
    pub selected: BTreeMap<Span, Span>,
}

#[derive(Default)]
pub(super) struct Selections {
    names: BTreeMap<Span, Span>,
    pub(super) targets: BTreeMap<Span, Span>,
}

impl Selections {
    pub(super) fn record(&mut self, site: Span, implementation: Span) {
        if let Some(&name) = self.names.get(&implementation) {
            self.targets.insert(site, name);
        }
    }
}

impl Navigation {
    /// Use local declarations when parsing stopped before module binding.
    /// A qualified path still has multiple segments and cannot match here.
    pub(crate) fn recover(&mut self, file: &File) {
        self.collect(&file.items, registry::AliasMembers::new());
    }

    pub(super) fn collect(
        &mut self,
        items: &[Item],
        aliases: registry::AliasMembers,
    ) -> Selections {
        let mut selections = Selections::default();
        let mut modules = BTreeMap::new();
        for item in items {
            let name = match &item.kind {
                ItemKind::Interface(op) => &op.function.name,
                ItemKind::Marker(marker) => &marker.name,
                ItemKind::InterfaceAlias(alias) => &alias.name,
                _ => continue,
            };
            modules.insert(name.as_str(), item.span.file);
        }
        let identity = |name: &str| {
            let module = modules.get(name).copied().unwrap_or(FileId::INVALID);
            (module, name.rsplit("::").next().unwrap().to_owned())
        };
        for item in items {
            let path = match &item.kind {
                ItemKind::Impl(imp) => &imp.interface,
                ItemKind::MarkerImpl(imp) if !imp.negative => &imp.interface,
                _ => continue,
            };
            if let [target] = path.segments.as_slice() {
                if !modules.contains_key(target.name.as_str()) && !frames::reserved(&target.name) {
                    continue;
                }
                selections.names.insert(path.span, target.name_span);
                self.implementations
                    .entry(identity(&target.name))
                    .or_default()
                    .insert(target.name_span);
            }
        }
        for (alias, members) in aliases {
            self.members.insert(
                identity(&alias),
                members.iter().map(|op| identity(op)).collect(),
            );
        }
        selections
    }
}
