//! A syntax-only view of a fragment. Keep the public labels independent of the
//! compiler's AST layout. No name resolution or recursive expansion runs here.
use super::schema::{Kind, Role};
use super::MAX_PACKET;
use crate::diagnostic::DiagnosticCode;
use crate::frontend::{
    ast::*,
    parser::{parse_fragment_with_markers, Category, FragmentSyntax},
};
use crate::ids::{FileId, Span};
use std::collections::BTreeMap;

pub(super) fn parse(text: &str, category: Category) -> Result<Vec<u8>, String> {
    let file = FileId::from_u32(0);
    let (syntax, markers) = match parse_fragment_with_markers(file, text, category) {
        Ok(syntax) => syntax,
        Err(errors) => {
            if let Some(limit) = errors
                .iter()
                .find(|e| matches!(e.code, DiagnosticCode::ResourceLimit(_)))
            {
                return Err(limit.message.clone());
            }
            // Syntax errors are recoverable. The caller can try another
            // category and only report the error if it chooses to.
            let error = &errors[0];
            let mut bytes = vec![1];
            bytes.extend(error.primary.start.to_le_bytes());
            bytes.extend(error.primary.end.to_le_bytes());
            bytes.extend(error.message.as_bytes());
            return Ok(bytes);
        }
    };
    let markers = match &syntax {
        FragmentSyntax::Item(f) => &f.proofs.markers,
        _ => &markers,
    };
    let mut tree = Tree {
        marker_names: markers.iter().map(|m| (m.span, m.name_span)).collect(),
        ..Tree::default()
    };
    match &syntax {
        FragmentSyntax::Item(f) => tree.file(f),
        FragmentSyntax::Expr(e) => tree.expr(Role::Root, e),
        FragmentSyntax::Type(ty) => tree.ty(Role::Root, ty),
        FragmentSyntax::Pattern(p) => tree.pattern(Role::Root, p),
    }
    tree.encode()
}

struct Node {
    role: Role,
    kind: Kind,
    parent: usize,
    next: usize,
    span: Span,
}

#[derive(Default)]
struct Tree {
    nodes: Vec<Node>,
    parent: usize,
    marker_names: BTreeMap<Span, Span>,
}

impl Tree {
    /// A fixed-width record contains four little-endian u32 values and two
    /// one-byte tags. The preorder position implicitly gives the node index.
    fn encode(self) -> Result<Vec<u8>, String> {
        const RECORD_BYTES: usize = 18;
        let size = 5 + self.nodes.len() * RECORD_BYTES;
        if size > MAX_PACKET {
            return Err("syntax snapshot exceeds compiler service byte limit".into());
        }
        let mut bytes = Vec::with_capacity(size);
        bytes.push(0);
        bytes.extend((self.nodes.len() as u32).to_le_bytes());
        for n in self.nodes {
            bytes.extend((n.parent as u32).to_le_bytes());
            bytes.extend((n.next as u32).to_le_bytes());
            bytes.extend(n.span.start.to_le_bytes());
            bytes.extend(n.span.end.to_le_bytes());
            bytes.push(n.kind as u8);
            bytes.push(n.role as u8);
        }
        Ok(bytes)
    }

    fn branch(&mut self, role: Role, kind: Kind, span: Span, body: impl FnOnce(&mut Self)) {
        let index = self.nodes.len();
        self.nodes.push(Node {
            role,
            kind,
            span,
            parent: self.parent,
            next: 0,
        });
        self.parent = index;
        body(self);
        self.parent = self.nodes[index].parent;
        self.nodes[index].next = self.nodes.len();
    }

    fn leaf(&mut self, role: Role, kind: Kind, span: Span) {
        self.branch(role, kind, span, |_| {});
    }

    fn name(&mut self, span: Span) {
        self.leaf(Role::Name, Kind::Name, span);
    }

    fn file(&mut self, f: &File) {
        // Preserve source order across the ordinary and proof namespaces.
        enum Decl<'a> {
            Import(Kind),
            Item(&'a Item),
            Law(&'a LawDef),
            Prove(&'a ProofDecl),
        }
        let mut declarations: Vec<_> = f.items.iter().map(|i| (i.span, Decl::Item(i))).collect();
        declarations.extend(
            f.imports
                .iter()
                .map(|i| (i.span, Decl::Import(Kind::Import))),
        );
        declarations.extend(
            f.proofs
                .law_imports
                .iter()
                .map(|i| (i.span, Decl::Import(Kind::LawImport))),
        );
        declarations.extend(f.proofs.laws.iter().map(|l| (l.span, Decl::Law(l))));
        declarations.extend(f.proofs.proofs.iter().map(|p| (p.span, Decl::Prove(p))));
        declarations.sort_unstable_by_key(|(span, _)| span.start);
        let single = declarations.len() == 1;
        let emit = |t: &mut Self, role| {
            for (span, item) in declarations {
                match item {
                    Decl::Import(kind) => t.leaf(role, kind, span),
                    Decl::Item(i) => t.item(role, i),
                    Decl::Law(law) => t.branch(role, Kind::Law, span, |t| {
                        t.name(law.name.span);
                        for p in &law.params {
                            t.branch(Role::Parameter, Kind::Parameter, p.span, |t| {
                                t.name(p.name.span);
                                match &p.kind {
                                    LawParamKind::Type(bounds) => t.bounds(bounds),
                                    LawParamKind::Callable(ty) => t.ty(Role::Type, ty),
                                }
                            });
                        }
                        for member in &law.members {
                            t.law_call(Role::Bound, member);
                        }
                    }),
                    Decl::Prove(p) => t.branch(role, Kind::Prove, span, |t| t.proof(p)),
                }
            }
        };
        if single {
            emit(self, Role::Root);
        } else {
            self.branch(Role::Root, Kind::File, f.span, |t| emit(t, Role::Item));
        }
    }

    fn law_call(&mut self, role: Role, call: &LawCall) {
        self.branch(role, Kind::Call, call.span, |t| {
            t.leaf(Role::Callee, Kind::Path, call.law.span);
            for arg in &call.args {
                t.leaf(Role::Argument, Kind::Name, arg.span);
            }
        });
    }

    fn proof(&mut self, proof: &ProofDecl) {
        match &proof.kind {
            ProofDeclKind::Law(call) => self.law_call(Role::Body, call),
            ProofDeclKind::Block(block) => {
                if let Some(root) = &block.root {
                    self.name(root.span);
                }
                for b in &block.bindings {
                    self.leaf(Role::Parameter, Kind::Name, b.parameter.span);
                    self.leaf(Role::Value, Kind::Name, b.value.span);
                }
                for premise in &block.given {
                    self.law_call(Role::Condition, premise);
                }
                for goal in &block.goals {
                    let kind = if goal.reach { Kind::Reach } else { Kind::Holds };
                    self.branch(Role::Statement, kind, goal.span, |t| {
                        if let Some(f) = &goal.function {
                            t.leaf(Role::Qualifier, Kind::Path, f.span);
                        }
                        t.name(goal.marker.span);
                    });
                }
            }
        }
    }

    fn item(&mut self, role: Role, item: &Item) {
        use ItemKind::*;
        let span = item.span;
        match &item.kind {
            Struct(d) => self.branch(role, Kind::Struct, span, |t| {
                t.name(d.name_span);
                t.generics(&d.generics);
                for f in &d.fields {
                    let kind = if f.private {
                        Kind::PrivateField
                    } else {
                        Kind::Field
                    };
                    t.branch(Role::Field, kind, f.span, |t| {
                        t.name(f.name_span);
                        t.ty(Role::Type, &f.ty);
                    });
                }
            }),
            Enum(d) => self.branch(role, Kind::Enum, span, |t| {
                t.name(d.name_span);
                t.generics(&d.generics);
                for v in &d.variants {
                    t.branch(Role::Variant, Kind::Variant, v.span, |t| {
                        t.name(v.name_span);
                        if let VariantPayload::Tuple(payload) = &v.payload {
                            t.types(Role::Payload, payload);
                        }
                    });
                }
            }),
            Fn(f) => self.branch(role, Kind::Fn, span, |t| {
                t.signature(f);
                t.block(Role::Body, &f.body);
            }),
            Destructor(f) => self.branch(role, Kind::Destructor, span, |t| {
                t.generics(&f.generics);
                t.params(&f.params);
                t.block(Role::Body, &f.body);
            }),
            Gen(g) => self.branch(role, Kind::Gen, span, |t| {
                t.name(g.name_span);
                t.generics(&g.generics);
                t.params(&g.params);
                t.ty(Role::YieldType, &g.yielded);
                t.block(Role::Body, &g.body);
            }),
            Interface(i) => self.branch(role, Kind::Interface, span, |t| t.signature(&i.function)),
            InterfaceAlias(a) => self.branch(role, Kind::InterfaceAlias, span, |t| {
                t.name(a.name_span);
                t.generics(&a.generics);
                t.bounds(&a.terms);
            }),
            Impl(i) => self.branch(role, Kind::Impl, span, |t| {
                t.generics(&i.function.generics);
                t.path(Role::Interface, &i.interface);
                t.types(Role::TypeArgument, &i.arguments);
                t.params(&i.function.params);
                // An omitted result uses a placeholder on the next token.
                if i.function.result.span.start < i.function.body.parameter_scope().start {
                    t.ty(Role::ReturnType, &i.function.result);
                }
                t.block(Role::Body, &i.function.body);
            }),
            Marker(m) => self.branch(role, Kind::Marker, span, |t| t.name(m.name_span)),
            MarkerImpl(m) => self.branch(role, Kind::MarkerImpl, span, |t| {
                t.generics(&m.generics);
                t.path(Role::Interface, &m.interface);
                t.ty(Role::Receiver, &m.receiver);
            }),
            Invalid => self.leaf(role, Kind::Expansion, span),
        }
    }

    fn signature(&mut self, f: &FnDef) {
        self.name(f.name_span);
        self.generics(&f.generics);
        self.params(&f.params);
        self.ty(Role::ReturnType, &f.result);
        if let Some(selector) = f.selector.as_ref().filter(|s| s.operator.is_some()) {
            self.leaf(Role::Operator, Kind::Operator, selector.name_span);
        }
    }

    fn params(&mut self, list: &[Parameter]) {
        for p in list {
            self.branch(Role::Parameter, Kind::Parameter, p.span, |t| {
                t.name(p.name_span);
                t.ty(Role::Type, &p.ty);
            });
        }
    }

    fn generics(&mut self, params: &[GenericParam]) {
        for p in params {
            let end = p.bounds.last().map_or(p.span.end, |b| b.span.end);
            self.branch(
                Role::GenericParam,
                Kind::Generic,
                Span { end, ..p.span },
                |t| {
                    t.name(p.span);
                    t.bounds(&p.bounds);
                },
            );
        }
    }

    fn bounds(&mut self, terms: &[ConstraintTerm]) {
        for term in terms {
            self.branch(Role::Bound, Kind::Bound, term.span, |t| {
                t.path(Role::Path, &term.path);
                for arg in &term.args {
                    match arg {
                        ConstraintArg::Type(ty) => t.ty(Role::TypeArgument, ty),
                        ConstraintArg::Hidden(p) => t.generics(std::slice::from_ref(p)),
                    }
                }
            });
        }
    }

    fn path(&mut self, role: Role, path: &PathExpr) {
        self.branch(role, Kind::Path, path.span, |t| {
            for s in &path.segments {
                t.leaf(Role::Segment, Kind::Name, s.name_span);
            }
        });
    }

    fn types(&mut self, role: Role, types: &[Type]) {
        for ty in types {
            self.ty(role, ty);
        }
    }

    fn ty(&mut self, role: Role, ty: &Type) {
        use TypeKind::*;
        let span = ty.span;
        match &ty.kind {
            Primitive(_) => self.leaf(role, Kind::Primitive, span),
            Dyn(p) | Path(p) => {
                let kind = if matches!(ty.kind, Dyn(_)) {
                    Kind::Dyn
                } else {
                    Kind::TypePath
                };
                self.branch(role, kind, span, |t| {
                    for s in &p.segments {
                        t.leaf(Role::Segment, Kind::Name, s.name_span);
                        t.types(Role::TypeArgument, &s.args);
                    }
                });
            }
            Reference { mutable, target } => self.branch(
                role,
                if *mutable { Kind::MutRef } else { Kind::Ref },
                span,
                |t| t.ty(Role::Type, target),
            ),
            Tuple(args) => self.branch(role, Kind::TupleType, span, |t| {
                t.types(Role::Element, args)
            }),
            Slice(ty) => self.branch(role, Kind::SliceType, span, |t| t.ty(Role::Element, ty)),
            InlineArray {
                element,
                length_span,
                ..
            } => self.branch(role, Kind::ArrayType, span, |t| {
                t.ty(Role::Element, element);
                t.leaf(Role::Length, Kind::Length, *length_span);
            }),
            Function { params, result } => self.branch(role, Kind::FnType, span, |t| {
                t.types(Role::Parameter, params);
                t.ty(Role::ReturnType, result);
            }),
            GeneratorFrame { .. } => self.leaf(role, Kind::Frame, span),
            Invalid => self.leaf(role, Kind::Expansion, span),
        }
    }

    fn pattern(&mut self, role: Role, p: &Pattern) {
        use PatternKind::*;
        match &p.kind {
            Wildcard => self.leaf(role, Kind::Wildcard, p.span),
            Literal(_) => self.leaf(role, Kind::Literal, p.span),
            Binding { name_span, .. } => {
                self.branch(role, Kind::Binding, p.span, |t| t.name(*name_span))
            }
            Tuple(items) => self.branch(role, Kind::TuplePattern, p.span, |t| {
                for item in items {
                    t.pattern(Role::Element, item);
                }
            }),
            Struct { path, fields } => self.branch(role, Kind::RecordPattern, p.span, |t| {
                t.path(Role::Path, path);
                for f in fields {
                    t.branch(Role::Field, Kind::Field, f.span, |t| {
                        t.name(f.name_span);
                        t.pattern(Role::Pattern, &f.pattern);
                    });
                }
            }),
            Variant { path, payload } => self.branch(role, Kind::VariantPattern, p.span, |t| {
                t.path(Role::Path, path);
                for item in payload.iter().flatten() {
                    t.pattern(Role::Payload, item);
                }
            }),
            Invalid => self.leaf(role, Kind::Expansion, p.span),
        }
    }

    fn block(&mut self, role: Role, b: &Block) {
        use StmtKind::*;
        // The header and the brace-delimited body can be copied separately.
        let mut prefix = 0;
        for requirement in b.requirements() {
            self.expr(Role::Condition, requirement);
            prefix += 1;
        }
        self.branch(role, Kind::Block, b.span, |t| {
            for (i, s) in b.stmts.iter().enumerate().skip(prefix) {
                match &s.kind {
                    Let(l) => t.branch(Role::Statement, Kind::Let, s.span, |t| {
                        t.pattern(Role::Pattern, &l.pattern);
                        if let Some(ty) = &l.ty {
                            t.ty(Role::Type, ty);
                        }
                        if let Some(e) = &l.init {
                            t.expr(Role::Initializer, e);
                        }
                    }),
                    Assign(a) => t.branch(Role::Statement, Kind::Assign, s.span, |t| {
                        t.expr(Role::Left, &a.target);
                        t.leaf(Role::Operator, Kind::Operator, a.op_span);
                        t.expr(Role::Right, &a.value);
                    }),
                    Drop(e) => t.branch(Role::Statement, Kind::Drop, s.span, |t| {
                        t.expr(Role::Operand, e)
                    }),
                    Yield(e) | Return(e) => {
                        let kind = if matches!(s.kind, Yield(_)) {
                            Kind::Yield
                        } else {
                            Kind::Return
                        };
                        t.branch(Role::Statement, kind, s.span, |t| {
                            if let Some(e) = e {
                                t.expr(Role::Value, e);
                            }
                        });
                    }
                    Break => t.leaf(Role::Statement, Kind::Break, s.span),
                    Continue => t.leaf(Role::Statement, Kind::Continue, s.span),
                    Expr { expr, semicolon } => {
                        let role = if !semicolon && i + 1 == b.stmts.len() {
                            Role::Tail
                        } else {
                            Role::Statement
                        };
                        t.expr(role, expr);
                    }
                    Block(b) => t.block(Role::Statement, b),
                    Invalid => t.leaf(Role::Statement, Kind::Expansion, s.span),
                }
            }
        });
    }

    fn condition(&mut self, role: Role, c: &IfExpr) {
        self.branch(role, Kind::If, c.span, |t| {
            t.expr(Role::Condition, &c.condition);
            t.block(Role::Then, &c.then_branch);
            match &c.else_branch {
                Some(ElseBranch::Block(b)) => t.block(Role::Else, b),
                Some(ElseBranch::If(c)) => t.condition(Role::Else, c),
                None => (),
            }
        });
    }

    fn expr(&mut self, role: Role, e: &Expr) {
        use ExprKind::*;
        let span = e.span;
        match &e.kind {
            Int(_) => self.leaf(role, Kind::Int, span),
            Float(_) => self.leaf(role, Kind::Float, span),
            String(_) => self.leaf(role, Kind::String, span),
            Bool(_) => self.leaf(role, Kind::Bool, span),
            Path(p) => self.path(role, p),
            Tuple(items) | Array(items) => {
                let kind = if matches!(e.kind, Tuple(_)) {
                    Kind::Tuple
                } else {
                    Kind::Array
                };
                self.branch(role, kind, span, |t| {
                    for v in items {
                        t.expr(Role::Element, v);
                    }
                });
            }
            Record(r) => self.branch(role, Kind::Record, span, |t| {
                t.expr(Role::Path, &r.path);
                for field in &r.fields {
                    t.branch(Role::Field, Kind::Field, field.span, |t| {
                        t.name(field.name_span);
                        t.expr(Role::Value, &field.value);
                    });
                }
            }),
            Block(b) => self.block(role, b),
            UnsafeBlock(b) => self.branch(role, Kind::Unsafe, span, |t| t.block(Role::Body, b)),
            Proof(ProofKind::Assert | ProofKind::Marker, condition) => {
                self.branch(role, Kind::ProofMarker, span, |t| {
                    t.name(t.marker_names[&span]);
                    if let Some(condition) = condition {
                        t.expr(Role::Condition, condition);
                    }
                })
            }
            Proof(ProofKind::Requires, condition) => self.branch(role, Kind::Call, span, |t| {
                let name = Span::new(span.file, span.start, span.start + "requires".len() as u32);
                t.branch(Role::Callee, Kind::Path, name, |t| {
                    t.leaf(Role::Segment, Kind::Name, name)
                });
                if let Some(condition) = condition {
                    t.expr(Role::Argument, condition);
                }
            }),
            If(c) => self.condition(role, c),
            Match(m) => self.branch(role, Kind::Match, span, |t| {
                t.expr(Role::Scrutinee, &m.operand);
                for arm in &m.arms {
                    t.branch(Role::Arm, Kind::Arm, arm.span, |t| {
                        t.pattern(Role::Pattern, &arm.pattern);
                        t.expr(Role::Body, &arm.body);
                    });
                }
            }),
            While(w) => self.branch(role, Kind::While, span, |t| {
                t.expr(Role::Condition, &w.condition);
                t.block(Role::Body, &w.body);
            }),
            For(f) => self.branch(role, Kind::For, span, |t| {
                t.pattern(Role::Pattern, &f.pattern);
                t.expr(Role::Iterable, &f.iter);
                t.block(Role::Body, &f.body);
            }),
            Closure(c) => self.branch(role, Kind::Closure, span, |t| {
                for p in &c.params {
                    t.branch(Role::Parameter, Kind::Parameter, p.span, |t| {
                        t.name(p.name_span);
                        if let Some(ty) = &p.ty {
                            t.ty(Role::Type, ty);
                        }
                    });
                }
                for cap in &c.captures {
                    t.branch(Role::Capture, Kind::Capture, cap.span, |t| {
                        t.name(cap.name_span);
                        if let Some(ty) = &cap.ty {
                            t.ty(Role::Type, ty);
                        }
                        t.expr(Role::Initializer, &cap.init);
                    });
                }
                t.expr(Role::Body, &c.body);
            }),
            Unary(u) => self.branch(role, Kind::Unary, span, |t| {
                t.leaf(Role::Operator, Kind::Operator, u.op_span);
                t.expr(Role::Operand, &u.expr);
            }),
            Binary(b) => self.branch(role, Kind::Binary, span, |t| {
                t.expr(Role::Left, &b.lhs);
                t.leaf(Role::Operator, Kind::Operator, b.op_span);
                t.expr(Role::Right, &b.rhs);
            }),
            Call(c) => self.branch(role, Kind::Call, span, |t| {
                t.expr(Role::Callee, &c.callee);
                for arg in &c.args {
                    t.expr(Role::Argument, &arg.expr);
                }
            }),
            Field(f) => self.branch(role, Kind::Field, span, |t| {
                t.expr(Role::Base, &f.base);
                for q in &f.qualifier {
                    t.leaf(Role::Qualifier, Kind::Name, q.name_span);
                }
                t.name(f.field.span());
            }),
            Index(i) => self.branch(role, Kind::Index, span, |t| {
                t.expr(Role::Base, &i.base);
                t.expr(Role::Index, &i.index);
            }),
            Slice(s) => self.branch(role, Kind::Slice, span, |t| {
                t.expr(Role::Base, &s.base);
                if let Some(start) = &s.start {
                    t.expr(Role::Start, start);
                }
                if let Some(end) = &s.end {
                    t.expr(Role::End, end);
                }
            }),
            Generic(g) => self.branch(role, Kind::GenericExpr, span, |t| {
                t.expr(Role::Base, &g.base);
                t.types(Role::TypeArgument, &g.args);
            }),
            Cast(c) => self.branch(role, Kind::Cast, span, |t| {
                t.expr(Role::Operand, &c.expr);
                let kind = if c.target.is_some() {
                    Kind::Primitive
                } else {
                    Kind::Expansion
                };
                t.leaf(Role::Type, kind, c.target_span);
            }),
            Try(v) => self.branch(role, Kind::Try, span, |t| t.expr(Role::Operand, v)),
            Paren(v) => self.branch(role, Kind::Paren, span, |t| t.expr(Role::Operand, v)),
            Invalid => self.leaf(role, Kind::Expansion, span),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Decode the public layout independently of Tree, including its skip links.
    fn assert_children(text: &str, category: Category, root: Kind, expected: &[(&str, Role)]) {
        let bytes = parse(text, category).unwrap();
        assert_eq!(bytes[0], 0, "{text}");
        let word = |i| u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap()) as usize;
        let count = word(1);
        assert_eq!(bytes.len(), 5 + count * 18);
        assert_eq!(word(5), 0);
        assert_eq!(word(9), count);
        assert_eq!(&bytes[21..23], &[root as u8, Role::Root as u8]);
        let mut i = 1;
        for &(spelling, role) in expected {
            let pos = 5 + 18 * i;
            assert_eq!(word(pos), 0);
            assert_eq!(&text[word(pos + 8)..word(pos + 12)], spelling);
            assert_eq!(bytes[pos + 17], role as u8, "{spelling}");
            i = word(pos + 4);
        }
        assert_eq!(i, count);
    }

    #[test]
    fn proof_items_and_named_markers_retain_exact_source_ranges() {
        assert_children(
            "import law ./L; law A(T) = B(T); prove A(u8);",
            Category::Item,
            Kind::File,
            &[
                ("import law ./L;", Role::Item),
                ("law A(T) = B(T);", Role::Item),
                ("prove A(u8);", Role::Item),
            ],
        );
        assert_children(
            "prove f { given A(T); reach #a; holds #a; }",
            Category::Item,
            Kind::Prove,
            &[
                ("f", Role::Name),
                ("A(T)", Role::Condition),
                ("reach #a", Role::Statement),
                ("holds #a", Role::Statement),
            ],
        );
        assert_children(
            "{ #a assert true; #b; }",
            Category::Expr,
            Kind::Block,
            &[("#a assert true", Role::Statement), ("#b", Role::Statement)],
        );
    }

    #[test]
    fn optional_slice_endpoints_have_distinct_roles() {
        for (input, role) in [("f(x)[n..]", Role::Start), ("f(x)[..n]", Role::End)] {
            assert_children(
                input,
                Category::Expr,
                Kind::Slice,
                &[("f(x)", Role::Base), ("n", role)],
            );
        }
    }

    #[test]
    fn operator_and_infix_call_nodes_keep_their_spelling_and_call_order() {
        assert_children(
            "interface<T> fn add(x:T,y:T)->T=`+`;",
            Category::Item,
            Kind::Interface,
            &[
                ("add", Role::Name),
                ("T", Role::GenericParam),
                ("x:T", Role::Parameter),
                ("y:T", Role::Parameter),
                ("T", Role::ReturnType),
                ("+", Role::Operator),
            ],
        );
        assert_children(
            "a`m::dot`b*c",
            Category::Expr,
            Kind::Call,
            &[
                ("m::dot", Role::Callee),
                ("a", Role::Argument),
                ("b*c", Role::Argument),
            ],
        );
    }

    #[test]
    fn declaration_type_and_pattern_roots_preserve_roles_and_spans() {
        assert_children(
            "fn check(n: usize) -> void requires(n > 0) requires(n < 10) { #ready; }",
            Category::Item,
            Kind::Fn,
            &[
                ("check", Role::Name),
                ("n: usize", Role::Parameter),
                ("void", Role::ReturnType),
                ("requires(n > 0)", Role::Condition),
                ("requires(n < 10)", Role::Condition),
                ("{ #ready; }", Role::Body),
            ],
        );
        assert_children(
            "fn take<T: Copy>(x: T) -> T { x }",
            Category::Item,
            Kind::Fn,
            &[
                ("take", Role::Name),
                ("T: Copy", Role::GenericParam),
                ("x: T", Role::Parameter),
                ("T", Role::ReturnType),
                ("{ x }", Role::Body),
            ],
        );
        assert_children(
            "fn(Array<u8>) -> bool",
            Category::Type,
            Kind::FnType,
            &[("Array<u8>", Role::Parameter), ("bool", Role::ReturnType)],
        );
        assert_children(
            "Choice::Pair((a,b), y)",
            Category::Pattern,
            Kind::VariantPattern,
            &[
                ("Choice::Pair", Role::Path),
                ("(a,b)", Role::Payload),
                ("y", Role::Payload),
            ],
        );
    }
}
