//! A syntax-only view of a fragment. Keep the public labels independent of the
//! compiler's AST layout. No name resolution or recursive expansion runs here.
use super::MAX_PACKET;
use crate::diagnostic::DiagnosticCode;
use crate::frontend::{
    ast::*,
    parser::{parse_fragment, Category, FragmentSyntax},
};
use crate::ids::{FileId, Span};

pub(super) fn parse(text: &str, category: Category) -> Result<Vec<u8>, String> {
    let file = FileId::from_u32(0);
    let syntax = match parse_fragment(file, text, category) {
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
    let mut tree = Tree::default();
    match syntax {
        FragmentSyntax::Item(f) if f.items.len() + f.imports.len() == 1 => tree.file(&f),
        FragmentSyntax::Item(f) => tree.branch("File", f.span, |t| t.file(&f)),
        FragmentSyntax::Expr(e) => tree.expr(&e),
        FragmentSyntax::Type(ty) => tree.ty(&ty),
        FragmentSyntax::Pattern(p) => tree.pattern(&p),
    }
    tree.encode()
}

struct Node {
    kind: &'static str,
    parent: usize,
    next: usize,
    span: Span,
}

#[derive(Default)]
struct Tree {
    nodes: Vec<Node>,
    parent: usize,
}

impl Tree {
    /// Preorder layout permits a single pass or constant-time subtree skips.
    /// Each six-word record references a name in the trailing string table.
    fn encode(self) -> Result<Vec<u8>, String> {
        let size =
            5 + self.nodes.len() * 24 + self.nodes.iter().map(|n| n.kind.len()).sum::<usize>();
        if size > MAX_PACKET {
            return Err("syntax snapshot exceeds compiler service byte limit".into());
        }
        let mut bytes = Vec::with_capacity(size);
        bytes.push(0);
        bytes.extend((self.nodes.len() as u32).to_le_bytes());
        let mut name = 5 + self.nodes.len() * 24;
        for n in &self.nodes {
            for field in [
                n.parent,
                n.next,
                n.span.start as usize,
                n.span.end as usize,
                name,
                name + n.kind.len(),
            ] {
                bytes.extend((field as u32).to_le_bytes());
            }
            name += n.kind.len();
        }
        for n in &self.nodes {
            bytes.extend(n.kind.as_bytes());
        }
        Ok(bytes)
    }

    fn branch(&mut self, kind: &'static str, span: Span, body: impl FnOnce(&mut Self)) {
        let index = self.nodes.len();
        self.nodes.push(Node {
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

    fn leaf(&mut self, kind: &'static str, span: Span) {
        self.branch(kind, span, |_| {});
    }

    fn name(&mut self, span: Span) {
        self.leaf("Name", span);
    }

    fn file(&mut self, f: &File) {
        let mut imports = f.imports.iter().peekable();
        for item in &f.items {
            while let Some(i) = imports.next_if(|i| i.span.start < item.span.start) {
                self.leaf("Import", i.span);
            }
            self.item(item);
        }
        for i in imports {
            self.leaf("Import", i.span);
        }
    }

    fn item(&mut self, item: &Item) {
        use ItemKind::*;
        let span = item.span;
        match &item.kind {
            Struct(d) => self.branch("Struct", span, |t| {
                t.name(d.name_span);
                t.generics(&d.generics);
                for f in &d.fields {
                    let kind = if f.private { "PrivateField" } else { "Field" };
                    t.branch(kind, f.span, |t| {
                        t.name(f.name_span);
                        t.ty(&f.ty);
                    });
                }
            }),
            Enum(d) => self.branch("Enum", span, |t| {
                t.name(d.name_span);
                t.generics(&d.generics);
                for v in &d.variants {
                    t.branch("Variant", v.span, |t| {
                        t.name(v.name_span);
                        if let VariantPayload::Tuple(payload) = &v.payload {
                            t.types(payload);
                        }
                    });
                }
            }),
            Fn(f) => self.branch("Fn", span, |t| {
                t.signature(f);
                t.block(&f.body);
            }),
            Destructor(f) => self.branch("Destructor", span, |t| {
                t.generics(&f.generics);
                t.params(&f.params);
                t.block(&f.body);
            }),
            Gen(g) => self.branch("Gen", span, |t| {
                t.name(g.name_span);
                t.generics(&g.generics);
                t.params(&g.params);
                t.ty(&g.yielded);
                t.block(&g.body);
            }),
            Interface(i) => self.branch("Interface", span, |t| t.signature(&i.function)),
            InterfaceAlias(a) => self.branch("InterfaceAlias", span, |t| {
                t.name(a.name_span);
                t.generics(&a.generics);
                t.bounds(&a.terms);
            }),
            Impl(i) => self.branch("Impl", span, |t| {
                t.generics(&i.function.generics);
                t.path(&i.interface);
                t.types(&i.arguments);
                t.params(&i.function.params);
                // Omitted result types use a placeholder on the opening brace.
                if i.function.result.span.start < i.function.body.span.start {
                    t.ty(&i.function.result);
                }
                t.block(&i.function.body);
            }),
            Marker(m) => self.branch("Marker", span, |t| t.name(m.name_span)),
            MarkerImpl(m) => self.branch("MarkerImpl", span, |t| {
                t.generics(&m.generics);
                t.path(&m.interface);
                t.ty(&m.receiver);
            }),
            Invalid => self.leaf("Expansion", span),
        }
    }

    fn signature(&mut self, f: &FnDef) {
        self.name(f.name_span);
        self.generics(&f.generics);
        self.params(&f.params);
        self.ty(&f.result);
    }

    fn params(&mut self, list: &[Parameter]) {
        for p in list {
            self.branch("Parameter", p.span, |t| {
                t.name(p.name_span);
                t.ty(&p.ty);
            });
        }
    }

    fn generics(&mut self, params: &[GenericParam]) {
        for p in params {
            let end = p.bounds.last().map_or(p.span.end, |b| b.span.end);
            self.branch("Generic", Span { end, ..p.span }, |t| {
                t.name(p.span);
                t.bounds(&p.bounds);
            });
        }
    }

    fn bounds(&mut self, terms: &[ConstraintTerm]) {
        for term in terms {
            self.branch("Bound", term.span, |t| {
                t.path(&term.path);
                for arg in &term.args {
                    match arg {
                        ConstraintArg::Type(ty) => t.ty(ty),
                        ConstraintArg::Hidden(p) => t.generics(std::slice::from_ref(p)),
                    }
                }
            });
        }
    }

    fn path(&mut self, path: &PathExpr) {
        self.branch("Path", path.span, |t| {
            for s in &path.segments {
                t.name(s.name_span);
            }
        });
    }

    fn types(&mut self, types: &[Type]) {
        for ty in types {
            self.ty(ty);
        }
    }

    fn ty(&mut self, ty: &Type) {
        use TypeKind::*;
        let span = ty.span;
        match &ty.kind {
            Primitive(_) => self.leaf("Primitive", span),
            Dyn(p) | Path(p) => {
                let kind = if matches!(ty.kind, Dyn(_)) {
                    "Dyn"
                } else {
                    "TypePath"
                };
                self.branch(kind, span, |t| {
                    for s in &p.segments {
                        t.name(s.name_span);
                        t.types(&s.args);
                    }
                });
            }
            Reference { mutable, target } => {
                self.branch(if *mutable { "MutRef" } else { "Ref" }, span, |t| {
                    t.ty(target)
                })
            }
            Tuple(args) => self.branch("TupleType", span, |t| t.types(args)),
            Slice(ty) => self.branch("SliceType", span, |t| t.ty(ty)),
            InlineArray {
                element,
                length_span,
                ..
            } => self.branch("ArrayType", span, |t| {
                t.ty(element);
                t.leaf("Length", *length_span);
            }),
            Function { params, result } => self.branch("FnType", span, |t| {
                t.types(params);
                t.ty(result);
            }),
            GeneratorFrame { .. } => self.leaf("Frame", span),
            Invalid => self.leaf("Expansion", span),
        }
    }

    fn pattern(&mut self, p: &Pattern) {
        use PatternKind::*;
        match &p.kind {
            Wildcard => self.leaf("Wildcard", p.span),
            Literal(_) => self.leaf("Literal", p.span),
            Binding { name_span, .. } => self.branch("Binding", p.span, |t| t.name(*name_span)),
            Tuple(items) => self.branch("TuplePattern", p.span, |t| {
                for item in items {
                    t.pattern(item);
                }
            }),
            Struct { path, fields } => self.branch("RecordPattern", p.span, |t| {
                t.path(path);
                for f in fields {
                    t.branch("Field", f.span, |t| {
                        t.name(f.name_span);
                        t.pattern(&f.pattern);
                    });
                }
            }),
            Variant { path, payload } => self.branch("VariantPattern", p.span, |t| {
                t.path(path);
                for item in payload.iter().flatten() {
                    t.pattern(item);
                }
            }),
            Invalid => self.leaf("Expansion", p.span),
        }
    }

    fn block(&mut self, b: &Block) {
        use StmtKind::*;
        self.branch("Block", b.span, |t| {
            for s in &b.stmts {
                match &s.kind {
                    Let(l) => t.branch("Let", s.span, |t| {
                        t.pattern(&l.pattern);
                        if let Some(ty) = &l.ty {
                            t.ty(ty);
                        }
                        if let Some(e) = &l.init {
                            t.expr(e);
                        }
                    }),
                    Assign(a) => t.branch("Assign", s.span, |t| {
                        t.expr(&a.target);
                        t.expr(&a.value);
                    }),
                    Drop(e) => t.branch("Drop", s.span, |t| t.expr(e)),
                    Yield(e) | Return(e) => {
                        let kind = if matches!(s.kind, Yield(_)) {
                            "Yield"
                        } else {
                            "Return"
                        };
                        t.branch(kind, s.span, |t| {
                            if let Some(e) = e {
                                t.expr(e);
                            }
                        });
                    }
                    Break => t.leaf("Break", s.span),
                    Continue => t.leaf("Continue", s.span),
                    Expr { expr, .. } => t.expr(expr),
                    Block(b) => t.block(b),
                    Invalid => t.leaf("Expansion", s.span),
                }
            }
        });
    }

    fn condition(&mut self, c: &IfExpr) {
        self.branch("If", c.span, |t| {
            t.expr(&c.condition);
            t.block(&c.then_branch);
            match &c.else_branch {
                Some(ElseBranch::Block(b)) => t.block(b),
                Some(ElseBranch::If(c)) => t.condition(c),
                None => (),
            }
        });
    }

    fn expr(&mut self, e: &Expr) {
        use ExprKind::*;
        let span = e.span;
        match &e.kind {
            Int(_) => self.leaf("Int", span),
            Float(_) => self.leaf("Float", span),
            String(_) => self.leaf("String", span),
            Bool(_) => self.leaf("Bool", span),
            Path(p) => self.path(p),
            Tuple(items) | Array(items) => {
                let kind = if matches!(e.kind, Tuple(_)) {
                    "Tuple"
                } else {
                    "Array"
                };
                self.branch(kind, span, |t| {
                    for v in items {
                        t.expr(v);
                    }
                });
            }
            Record(r) => self.branch("Record", span, |t| {
                t.expr(&r.path);
                for field in &r.fields {
                    t.branch("Field", field.span, |t| {
                        t.name(field.name_span);
                        t.expr(&field.value);
                    });
                }
            }),
            Block(b) => self.block(b),
            UnsafeBlock(b) => self.branch("Unsafe", span, |t| t.block(b)),
            If(c) => self.condition(c),
            Match(m) => self.branch("Match", span, |t| {
                t.expr(&m.operand);
                for arm in &m.arms {
                    t.branch("Arm", arm.span, |t| {
                        t.pattern(&arm.pattern);
                        t.expr(&arm.body);
                    });
                }
            }),
            While(w) => self.branch("While", span, |t| {
                t.expr(&w.condition);
                t.block(&w.body);
            }),
            For(f) => self.branch("For", span, |t| {
                t.pattern(&f.pattern);
                t.expr(&f.iter);
                t.block(&f.body);
            }),
            Closure(c) => self.branch("Closure", span, |t| {
                for p in &c.params {
                    t.branch("Parameter", p.span, |t| {
                        t.name(p.name_span);
                        if let Some(ty) = &p.ty {
                            t.ty(ty);
                        }
                    });
                }
                for cap in &c.captures {
                    t.branch("Capture", cap.span, |t| {
                        t.name(cap.name_span);
                        if let Some(ty) = &cap.ty {
                            t.ty(ty);
                        }
                        t.expr(&cap.init);
                    });
                }
                t.expr(&c.body);
            }),
            Unary(u) => self.branch("Unary", span, |t| {
                t.leaf("Operator", u.op_span);
                t.expr(&u.expr);
            }),
            Binary(b) => self.branch("Binary", span, |t| {
                t.expr(&b.lhs);
                t.leaf("Operator", b.op_span);
                t.expr(&b.rhs);
            }),
            Call(c) => self.branch("Call", span, |t| {
                t.expr(&c.callee);
                for arg in &c.args {
                    t.expr(&arg.expr);
                }
            }),
            Field(f) => self.branch("Field", span, |t| {
                t.expr(&f.base);
                for q in &f.qualifier {
                    t.name(q.name_span);
                }
                t.name(f.field.span());
            }),
            Index(i) => self.branch("Index", span, |t| {
                t.expr(&i.base);
                t.expr(&i.index);
            }),
            Slice(s) => self.branch("Slice", span, |t| {
                t.expr(&s.base);
                if let Some(start) = &s.start {
                    t.expr(start);
                }
                if let Some(end) = &s.end {
                    t.expr(end);
                }
            }),
            Generic(g) => self.branch("GenericExpr", span, |t| {
                t.expr(&g.base);
                t.types(&g.args);
            }),
            Cast(c) => self.branch("Cast", span, |t| {
                t.expr(&c.expr);
                let kind = if c.target.is_some() {
                    "Primitive"
                } else {
                    "Expansion"
                };
                t.leaf(kind, c.target_span);
            }),
            Try(v) => self.branch("Try", span, |t| t.expr(v)),
            Paren(v) => self.branch("Paren", span, |t| t.expr(v)),
            Invalid => self.leaf("Expansion", span),
        }
    }
}
