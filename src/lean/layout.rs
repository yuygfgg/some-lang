//! Compact only the aggregate layouts reached by this call graph.
//! A distinct type instantiation always receives a distinct layout index.

use crate::ids::{TypeDefId, TypeId};
use crate::lean::abi::{self as lean, list, nat, Owned};
use crate::lean::callable::Environments;
use crate::runtime::RuntimeLayouts;
use crate::types::{
    BuiltinType, Definitions, TypeDefKind, TypeInterner, TypeKind, TypeSubstitution,
};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;
type Tables = (
    lean::List<lean::Layout>,
    lean::List<(lean::Nat, lean::Resource)>,
);

/// Nominal declarations on a path from a concrete MIR storage root.
/// Only the prefix above the last indirection can close a recursive edge.
#[derive(Clone, Default)]
pub(super) struct LayoutPath {
    owners: Vec<(TypeDefId, usize)>,
    indirect: Option<usize>,
}

impl LayoutPath {
    pub(super) fn inline(&self) -> bool {
        self.indirect.is_none()
    }
}

// View targets supply type identities for references. The reference carries
// the layout, so a proof input cannot construct a target as an aggregate.
fn has_no_constructor(defs: &Definitions, definition: TypeDefId) -> bool {
    matches!(
        defs.type_def(definition).map(|d| &d.kind),
        Some(
            TypeDefKind::Builtin(BuiltinType::Range | BuiltinType::Strided | BuiltinType::Lanes)
                | TypeDefKind::ForeignHandle
        )
    )
}

pub struct Layouts {
    pub environments: Environments,
    pub indices: BTreeMap<TypeId, usize>,
    order: Vec<TypeId>,
    types: BTreeMap<TypeId, Owned<lean::Ty>>,
    type_only: BTreeSet<TypeId>,
    array: TypeDefId,
    boxed: TypeDefId,
}

impl Layouts {
    pub fn new(defs: &Definitions) -> Result<Self> {
        let ids = defs
            .prelude_type_ids()
            .ok_or("missing prelude type identities")?;
        Ok(Self {
            environments: Environments::default(),
            indices: BTreeMap::new(),
            order: Vec::new(),
            types: BTreeMap::new(),
            type_only: BTreeSet::new(),
            array: ids.array,
            boxed: ids.boxed,
        })
    }

    /// Reserve nominal indices for the formal types of one proof. The Lean
    /// family substitutes these indices before invoking the runtime.
    pub(super) fn reserve_parameters(&mut self, ids: &[TypeId]) {
        for &id in ids {
            let index = self.order.len();
            self.indices.insert(id, index);
            self.order.push(id);
            self.types.insert(id, lean::type_aggregate(nat(index)));
        }
    }

    fn is_handle(&self, id: TypeDefId) -> bool {
        id == self.array || id == self.boxed
    }

    /// An indirect recursive field can name infinitely many distinct
    /// instantiations, e.g. Tree<T> containing Array<Tree<Box<T>>>.
    /// A handle mentions its payload type but does not create a payload.
    /// Stop growing the declaration here. A direct storage or construction
    /// root anywhere in the graph promotes the exact instance back to a
    /// full layout, including all its inline fields and its destructor.
    pub(super) fn expand(
        &mut self,
        types: &TypeInterner,
        defs: &Definitions,
        ty: TypeId,
        path: &mut LayoutPath,
    ) -> Result<bool> {
        match types.resolve(ty) {
            // A zero-length array also mentions a type without storing a
            // single inline element. The language permits recursion here.
            TypeKind::Reference { .. }
            | TypeKind::Slice { .. }
            | TypeKind::InlineArray { length: 0, .. } => {
                path.indirect = Some(path.owners.len());
            }
            TypeKind::Nominal { definition, .. } => {
                let depth = self.check_type(types, defs, ty)?;
                if has_no_constructor(defs, *definition) {
                    return Ok(false);
                }
                if defs
                    .type_def(*definition)
                    .and_then(|d| d.builtin())
                    .is_some()
                {
                    path.indirect = Some(path.owners.len());
                    return Ok(true);
                }
                if let Some(end) = path.indirect {
                    if self.type_only.contains(&ty)
                        || path.owners[..end]
                            .iter()
                            .any(|&(def, old)| def == *definition && depth > old)
                    {
                        self.type_only.insert(ty);
                        return Ok(false);
                    }
                }
                self.type_only.remove(&ty);
                path.owners.push((*definition, depth));
            }
            _ => {}
        }
        Ok(true)
    }

    /// The ownership checker can summarize a Box without its payload.
    /// Concrete bodies and layouts retain that payload. Bound the full
    /// instantiation, including unused type arguments, before expanding it.
    pub fn check_type(
        &self,
        types: &TypeInterner,
        defs: &Definitions,
        root: TypeId,
    ) -> Result<usize> {
        let mut pending = vec![(root, 1)];
        let mut remaining = crate::analysis::SpecializationLimits::default().max_states;
        let mut max_depth = 0;
        while let Some((id, depth)) = pending.pop() {
            if remaining == 0 {
                return Err("concrete MIR type exceeds the specialization budget".into());
            }
            remaining -= 1;
            max_depth = max_depth.max(depth);
            let children = match types.resolve(id) {
                TypeKind::Tuple(fields)
                | TypeKind::GeneratorFrame {
                    arguments: fields, ..
                }
                | TypeKind::Closure {
                    arguments: fields, ..
                } => fields.as_slice(),
                TypeKind::Function(id) => {
                    let sig = types.callable(*id).ok_or("missing callable signature")?;
                    pending.push((sig.result, depth + 1));
                    pending.extend(sig.parameters.iter().map(|p| (p.passing_type, depth + 1)));
                    continue;
                }
                TypeKind::InlineArray { element, .. } | TypeKind::Slice { element } => {
                    std::slice::from_ref(element)
                }
                TypeKind::Reference { target, .. } => std::slice::from_ref(target),
                TypeKind::Nominal {
                    definition,
                    arguments,
                } => {
                    if !self.is_handle(*definition) && defs.type_def(*definition).is_none() {
                        return Err(format!("unsupported concrete type {definition}"));
                    }
                    arguments.as_slice()
                }
                TypeKind::Parameter(_) if self.indices.contains_key(&id) => continue,
                TypeKind::Integer(_)
                | TypeKind::Float(_)
                | TypeKind::Bool
                | TypeKind::Void
                | TypeKind::Never => continue,
                other => return Err(format!("unsupported concrete type {other:?}")),
            };
            pending.extend(children.iter().map(|&child| (child, depth + 1)));
        }
        Ok(max_depth)
    }

    /// Runtime observations use exactly the types allocated by capture.
    pub fn lookup(&self, id: TypeId) -> Option<Owned<lean::Ty>> {
        self.types.get(&id).map(Owned::share)
    }

    pub fn ty(&mut self, types: &TypeInterner, id: TypeId) -> Result<Owned<lean::Ty>> {
        if let Some(ty) = self.types.get(&id) {
            return Ok(ty.share());
        }
        let ty = match types.get(id).ok_or("unknown local type")? {
            TypeKind::Bool => lean::type_bool(),
            TypeKind::Integer(t) => lean::type_int((*t).into()),
            TypeKind::Float(t) => lean::type_float((*t).into()),
            TypeKind::Void => lean::type_unit(),
            TypeKind::Never => lean::type_never(),
            TypeKind::Reference { mode, target } => {
                let (ty, slice) = match *types.resolve(*target) {
                    TypeKind::Slice { element } => (element, true),
                    _ => (*target, false),
                };
                lean::type_ref((*mode).into(), self.ty(types, ty)?, slice.into())
            }
            TypeKind::Nominal {
                definition,
                arguments,
            } if self.is_handle(*definition) => {
                let &[item] = arguments.as_slice() else {
                    return Err("invalid handle type".into());
                };
                let ty = self.ty(types, item)?;
                if *definition == self.array {
                    lean::type_array(ty)
                } else {
                    lean::type_box(ty)
                }
            }
            TypeKind::Tuple(_)
            | TypeKind::InlineArray { .. }
            | TypeKind::Nominal { .. }
            | TypeKind::GeneratorFrame { .. }
            | TypeKind::Function(_) => {
                let index = *self.indices.entry(id).or_insert_with(|| {
                    self.order.push(id);
                    self.order.len() - 1
                });
                lean::type_aggregate(nat(index))
            }
            ty => return Err(format!("unsupported MIR type {ty:?}")),
        };
        self.types.insert(id, ty.share());
        Ok(ty)
    }

    fn fields(
        &mut self,
        types: &mut TypeInterner,
        fields: &[TypeId],
        subst: &TypeSubstitution,
    ) -> Result<lean::List<lean::Ty>> {
        let mut values = Vec::new();
        for &field in fields {
            let ty = types.substitute(field, subst);
            values.push(self.ty(types, ty)?);
        }
        Ok(list(values.into_iter()))
    }

    pub fn names(&self, types: &TypeInterner, defs: &Definitions) -> lean::List<lean::LayoutInfo> {
        fn short(name: &str) -> &str {
            name.strip_prefix("<proof:type:")
                .and_then(|s| s.strip_suffix('>'))
                .unwrap_or_else(|| name.rsplit("::").next().unwrap_or_default())
        }
        let label = |symbol| lean::string(defs.symbol_name(symbol).map_or("", short));
        list(self.order.iter().map(|&id| {
            let nominal = match types.resolve(id) {
                TypeKind::Nominal { definition, .. } => defs.type_def(*definition),
                _ => None,
            };
            let name = nominal.map_or_else(|| lean::string(""), |def| label(def.name));
            let fields = nominal.and_then(|def| def.fields()).unwrap_or_default();
            lean::layout_info(
                name,
                lean::string(&types.describe(id, defs, short)),
                list(fields.iter().map(|field| label(field.name))),
            )
        }))
    }

    pub fn variant_names(
        &self,
        types: &TypeInterner,
        defs: &Definitions,
    ) -> lean::List<lean::VariantName> {
        let mut seen = BTreeSet::new();
        let mut names = Vec::new();
        for &id in &self.order {
            let TypeKind::Nominal { definition, .. } = types.resolve(id) else {
                continue;
            };
            if !seen.insert(*definition) {
                continue;
            }
            let Some(def) = defs.type_def(*definition) else {
                continue;
            };
            let Some(variants) = def.variants() else {
                continue;
            };
            let name = |symbol| {
                defs.symbol_name(symbol)
                    .and_then(|s| s.rsplit("::").next())
                    .unwrap_or_default()
            };
            for variant in variants {
                names.push(lean::variant_name(
                    lean::string(name(def.name)),
                    lean::string(name(variant.name)),
                    nat(variant.id.index()),
                ));
            }
        }
        list(names.into_iter())
    }

    pub fn build(
        &mut self,
        types: &mut TypeInterner,
        tables: &RuntimeLayouts,
        defs: &Definitions,
        generators: &BTreeMap<TypeId, usize>,
    ) -> Result<Tables> {
        let mut values = Vec::new();
        let mut resources = Vec::new();
        while let Some(&id) = self.order.get(values.len()) {
            self.check_type(types, defs, id)?;
            let value = match types.resolve(id).clone() {
                TypeKind::Parameter(_) if self.indices.contains_key(&id) => {
                    lean::layout_tuple(list(std::iter::empty()))
                }
                TypeKind::GeneratorFrame { .. } => {
                    let body = generators.get(&id).ok_or("unresolved generator frame")?;
                    resources.push(lean::resource(
                        nat(values.len()),
                        lean::generator(nat(*body)),
                    ));
                    lean::layout_tuple(list(std::iter::empty()))
                }
                TypeKind::InlineArray { element, length } => lean::layout_array(
                    self.ty(types, element)?,
                    nat(usize::try_from(length).map_err(|_| "array length does not fit usize")?),
                ),
                TypeKind::Function(_) => {
                    let mut variants = Vec::new();
                    for implementation in self.environments.implementations(id).to_vec() {
                        let mut fields = Vec::new();
                        for ty in implementation.fields {
                            fields.push(self.ty(types, ty)?);
                        }
                        variants.push(list(fields.into_iter()));
                    }
                    lean::layout_callable(list(variants.into_iter()))
                }
                TypeKind::Tuple(fields) => {
                    let entries = fields
                        .into_iter()
                        .map(|ty| self.ty(types, ty))
                        .collect::<Result<Vec<_>>>()?;
                    lean::layout_tuple(list(entries.into_iter()))
                }
                TypeKind::Nominal {
                    definition,
                    arguments,
                } => {
                    let builtin = defs.type_def(definition).and_then(|d| d.builtin());
                    if has_no_constructor(defs, definition) || self.type_only.contains(&id) {
                        let kind = if defs
                            .type_def(definition)
                            .is_some_and(|d| d.kind == TypeDefKind::ForeignHandle)
                        {
                            lean::foreign_handle()
                        } else {
                            lean::type_only()
                        };
                        resources.push(lean::resource(nat(values.len()), kind));
                        values.push(lean::layout_enum(
                            nat(definition.index()),
                            list(std::iter::empty()),
                        ));
                        continue;
                    }
                    if let Some(kind) = builtin {
                        let handle = match (kind, arguments.as_slice()) {
                            (BuiltinType::Matrix, [element]) => {
                                lean::matrix(self.ty(types, *element)?)
                            }
                            (BuiltinType::RowView, [element]) => {
                                lean::row_view(self.ty(types, *element)?)
                            }
                            (BuiltinType::TaskGroup, []) => lean::task_group(),
                            (BuiltinType::Task, [ty]) => lean::task(self.ty(types, *ty)?),
                            (BuiltinType::Atomic, [ty]) => lean::atomic(self.ty(types, *ty)?),
                            (BuiltinType::Shared, [ty]) => lean::shared(self.ty(types, *ty)?),
                            (BuiltinType::Claim, [ty]) => lean::claim(self.ty(types, *ty)?),
                            _ => return Err(format!("invalid resource {kind:?}")),
                        };
                        resources.push(lean::resource(nat(values.len()), handle));
                        values.push(lean::layout_record(
                            nat(definition.index()),
                            list(std::iter::empty()),
                        ));
                        continue;
                    }
                    let subst = tables.bindings(types, id).map_err(|e| e.to_string())?;
                    if let Some(record) = tables.record(definition) {
                        let mut fields = Vec::new();
                        for field in &record.fields {
                            let ty = types.substitute(field.ty, &subst);
                            fields.push(lean::field_decl(
                                nat(field.field.index()),
                                self.ty(types, ty)?,
                            ));
                        }
                        lean::layout_record(nat(definition.index()), list(fields.into_iter()))
                    } else if let Some(variants) =
                        defs.type_def(definition).and_then(|d| d.variants())
                    {
                        let mut entries = Vec::new();
                        for v in variants {
                            let template = tables.variant(v.id).ok_or("unknown variant layout")?;
                            entries.push(lean::variant_decl(
                                nat(v.id.index()),
                                self.fields(types, &template.payload, &subst)?,
                            ));
                        }
                        lean::layout_enum(nat(definition.index()), list(entries.into_iter()))
                    } else {
                        return Err(format!(
                            "unsupported MIR type {}",
                            types.describe(id, defs, |s| s)
                        ));
                    }
                }
                _ => return Err("expected an aggregate layout".into()),
            };
            values.push(value);
        }
        Ok((list(values.into_iter()), list(resources.into_iter())))
    }
}
