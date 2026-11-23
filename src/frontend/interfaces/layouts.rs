//! A destructor is attached to its nominal definition. When the destructor
//! needs a concrete interface implementation, specialize the definition and
//! its hook together so all implicit cleanup sites select that same body.
use super::*;

pub(super) fn key(name: &str) -> String {
    format!("<layout:{name}>")
}

pub(super) fn is_layout(key: &str) -> bool {
    key.starts_with("<layout:")
}

#[derive(Default)]
pub(super) struct Layouts {
    pub(super) hooks: BTreeMap<String, FnDef>,
    instances: BTreeMap<(String, Vec<String>), String>,
    pub(super) pending: VecDeque<Layout>,
}

pub(super) struct Layout {
    original: String,
    name: String,
    args: Vec<Type>,
}

pub(super) fn aggregate_parts(
    kind: &mut ItemKind,
) -> Option<(&mut String, &mut Vec<GenericParam>, Vec<&mut Type>)> {
    Some(match kind {
        ItemKind::Struct(s) => (
            &mut s.name,
            &mut s.generics,
            s.fields.iter_mut().map(|f| &mut f.ty).collect(),
        ),
        ItemKind::Enum(e) => (
            &mut e.name,
            &mut e.generics,
            e.variants
                .iter_mut()
                .filter_map(|v| match &mut v.payload {
                    VariantPayload::Tuple(ts) => Some(ts),
                    _ => None,
                })
                .flatten()
                .collect(),
        ),
        _ => return None,
    })
}

fn receiver(f: &FnDef) -> Option<&TypePathSegment> {
    let [p] = f.params.as_slice() else {
        return None;
    };
    let TypeKind::Reference { target, .. } = &p.ty.kind else {
        return None;
    };
    let TypeKind::Path(path) = &target.kind else {
        return None;
    };
    let [s] = path.segments.as_slice() else {
        return None;
    };
    Some(s)
}

impl Elaborator {
    pub(super) fn lower_pattern_path(
        &mut self,
        path: &mut PathExpr,
        value: Option<&Type>,
        scope: &Scope,
    ) -> Outcome<()> {
        let Some(Type {
            kind: TypeKind::Path(owner),
            ..
        }) = value
        else {
            return Ok(());
        };
        let [owner] = owner.segments.as_slice() else {
            return Ok(());
        };
        let Some(name) = path.segments.first_mut() else {
            return Ok(());
        };
        if name.name == owner.name && !owner.args.is_empty() {
            let mut owner = owner.clone();
            if self.specialize_layout(&mut owner, &scope.assumptions)? {
                name.name = owner.name;
            }
        }
        Ok(())
    }

    pub(super) fn register_layout_hook(&mut self, f: &FnDef) {
        if let Some(s) = receiver(f).filter(|_| !f.generics.is_empty()) {
            self.specializations.depends_on(key(&s.name), &f.name);
            self.specializations.reference(f, false);
            self.layouts.hooks.insert(s.name.clone(), f.clone());
        }
    }

    pub(super) fn specialize_layout(
        &mut self,
        s: &mut TypePathSegment,
        assumptions: &[GenericParam],
    ) -> Outcome<bool> {
        let params = self
            .records
            .get(&s.name)
            .map(|r| &r.generics)
            .or_else(|| self.enums.get(&s.name).map(|e| &e.generics));
        let Some(params) = params.filter(|ps| !ps.is_empty() && ps.len() == s.args.len()) else {
            return Ok(false);
        };
        if !self.specializations.references(&key(&s.name)) {
            return Ok(false);
        }
        let rigid = generics_with_hidden(assumptions)
            .into_iter()
            .map(|p| p.name)
            .collect();
        if s.args
            .iter()
            .any(|t| expressions::unbound(t, &rigid, &Bindings::new()))
        {
            return Ok(false);
        }
        let instance = (
            s.name.clone(),
            s.args.iter().map(type_key).collect::<Vec<_>>(),
        );
        let name = if let Some(name) = self.layouts.instances.get(&instance) {
            name.clone()
        } else {
            if self.layouts.instances.len() >= 1024 || instance.1.iter().any(|s| s.len() > 4096) {
                return Err(error(
                    s.name_span,
                    "interface layout specialization limit exceeded",
                ));
            }
            let mut bindings = params
                .iter()
                .zip(&s.args)
                .map(|(p, t)| (p.name.clone(), t.clone()))
                .collect();
            self.registry
                .check_bounds_in(params, &mut bindings, assumptions, s.name_span)?;
            let name = format!("<layout:{}:{}>", s.name, self.layouts.instances.len());
            self.layouts.instances.insert(instance, name.clone());
            self.layouts.pending.push_back(Layout {
                original: s.name.clone(),
                name: name.clone(),
                args: s.args.clone(),
            });
            name
        };
        s.name = name;
        s.args.clear();
        s.args_span = None;
        Ok(true)
    }

    pub(super) fn aggregate(&mut self, item: &mut Item, layout: Option<&Layout>) -> Outcome<()> {
        let (name, params, fields) =
            aggregate_parts(&mut item.kind).expect("aggregate declaration");
        let mut scope = Scope::default();
        if let Some(layout) = layout {
            *name = layout.name.clone();
            scope.substitutions = params
                .iter()
                .zip(&layout.args)
                .map(|(p, t)| (p.name.clone(), t.clone()))
                .collect();
            self.registry
                .check_bounds_in(params, &mut scope.substitutions, &[], item.span)?;
            params.clear();
        } else {
            scope.assumptions = params.clone();
            *params = self.registry.lowered_parameters(params)?;
        }
        for field in fields {
            *field = self.lower_ty(field, &scope)?;
        }
        Ok(())
    }

    pub(super) fn emit_layout(&mut self, layout: Layout, out: &mut Vec<Item>) -> Outcome<()> {
        let kind = if let Some(s) = self.records.get(&layout.original) {
            ItemKind::Struct(s.clone())
        } else {
            ItemKind::Enum(self.enums[&layout.original].clone())
        };
        let span = match &kind {
            ItemKind::Struct(s) => s.span,
            ItemKind::Enum(e) => e.span,
            _ => unreachable!(),
        };
        let mut item = Item {
            span,
            exported: false,
            kind,
        };
        self.aggregate(&mut item, Some(&layout))?;
        out.push(item);
        out.extend(
            self.registry
                .specialized_markers(&layout.original, &named(&layout.name, vec![], span)),
        );

        if let Some(mut hook) = self.layouts.hooks.get(&layout.original).cloned() {
            let head = receiver(&hook).unwrap();
            let vars = param_names(&hook);
            let mut bindings = Bindings::new();
            if head.args.len() != layout.args.len()
                || !head
                    .args
                    .iter()
                    .zip(&layout.args)
                    .all(|(pat, t)| registry::match_type(pat, t, &vars, &mut bindings))
            {
                return Err(error(
                    hook.span,
                    "a destructor must cover every instance of its type",
                ));
            }
            self.registry
                .check_bounds_in(&hook.generics, &mut bindings, &[], hook.span)?;
            hook.name = format!("<drop:{}>", layout.name);
            self.function(&mut hook, bindings, false)?;
            out.push(Item {
                span: hook.span,
                exported: false,
                kind: ItemKind::Destructor(hook),
            });
        }
        Ok(())
    }
}
