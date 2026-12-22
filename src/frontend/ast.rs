//! Source AST with ordered children and a span on every node.
//!
//! The AST is deliberately untyped: it records syntax only. Declaration
//! collection, name resolution, and type checking consume these nodes later.
//! Lists preserve written order; nothing here is stored in a map.

use crate::ids::Span;

use super::token::{FloatLiteral, IntLiteral, Keyword, PrimitiveType, StringLiteral};

/// A parsed source file.
#[derive(Debug, Clone, PartialEq)]
pub struct File {
    pub imports: Vec<Import>,
    pub items: Vec<Item>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Import {
    /// The written module path, including its namespace or relative prefix.
    pub path: String,
    pub alias: Option<String>,
    pub alias_span: Option<Span>,
    pub exported: bool,
    pub span: Span,
}

/// A top-level declaration.
#[derive(Debug, Clone, PartialEq)]
pub struct Item {
    pub exported: bool,
    pub kind: ItemKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ItemKind {
    Interface(InterfaceDef),
    InterfaceAlias(InterfaceAlias),
    Marker(MarkerDef),
    MarkerImpl(MarkerImpl),
    Impl(ImplDef),
    Struct(StructDef),
    Enum(EnumDef),
    Fn(FnDef),
    /// A compiler-invoked function. Its name cannot appear in source.
    Destructor(FnDef),
    Gen(GenDef),
    Invalid,
}

#[derive(Debug, Clone, PartialEq)]
pub struct GenericParam {
    pub name: String,
    pub bounds: Vec<ConstraintTerm>,
    pub span: Span,
}

impl GenericParam {
    /// Enumerate the declared parameters first, then the hidden outputs of
    /// their constraints. Elaboration uses this order for type arguments.
    pub fn with_hidden(params: &[Self]) -> impl Iterator<Item = &Self> {
        let mut pending: std::collections::VecDeque<_> = params.iter().collect();
        std::iter::from_fn(move || {
            let param = pending.pop_front()?;
            for arg in param.bounds.iter().flat_map(|term| &term.args) {
                if let ConstraintArg::Hidden(hidden) = arg {
                    pending.push_back(hidden);
                }
            }
            Some(param)
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstraintKind {
    Require,
    Remove,
    Exclude,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ConstraintTerm {
    pub kind: ConstraintKind,
    pub path: PathExpr,
    pub args: Vec<ConstraintArg>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ConstraintArg {
    Type(Type),
    Hidden(GenericParam),
}

#[derive(Debug, Clone, PartialEq)]
pub struct InterfaceDef {
    pub function: FnDef,
    /// Index of the first parameter to the right of the dependency arrow.
    pub determined_from: Option<usize>,
    pub unsafe_: bool,
    /// Implementations must belong to the operation's or receiver's package.
    pub owned: bool,
}

/// An interface predicate without a callable operation.
#[derive(Debug, Clone, PartialEq)]
pub struct MarkerDef {
    pub name: String,
    pub name_span: Span,
    pub unsafe_: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MarkerImpl {
    pub interface: PathExpr,
    pub receiver: Type,
    pub generics: Vec<GenericParam>,
    pub negative: bool,
    pub unsafe_: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct InterfaceAlias {
    pub name: String,
    pub name_span: Span,
    pub generics: Vec<GenericParam>,
    pub terms: Vec<ConstraintTerm>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ImplDef {
    pub interface: PathExpr,
    pub arguments: Vec<Type>,
    pub function: FnDef,
    pub unsafe_: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ReceiverSelector {
    pub parameter: usize,
    /// An operator uses its first operand as receiver. Dot selectors use their name.
    pub operator: Option<Operator>,
    pub name: String,
    pub name_span: Span,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct StructDef {
    pub name: String,
    pub name_span: Span,
    /// An opaque prelude type or a source-declared C handle.
    pub opaque: bool,
    pub generics: Vec<GenericParam>,
    pub fields: Vec<FieldDef>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FieldDef {
    pub private: bool,
    pub name: String,
    pub name_span: Span,
    pub ty: Type,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct EnumDef {
    pub name: String,
    pub name_span: Span,
    pub generics: Vec<GenericParam>,
    pub variants: Vec<EnumVariant>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct EnumVariant {
    pub name: String,
    pub name_span: Span,
    pub payload: VariantPayload,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum VariantPayload {
    Unit,
    Tuple(Vec<Type>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Parameter {
    pub name: String,
    pub name_span: Span,
    pub mutable: bool,
    pub vacant: bool,
    pub ty: Type,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForeignBinding {
    /// The compiler supplies the definition for a private runtime binding.
    pub(crate) runtime: bool,
    /// The C symbol before module binding qualifies the source name.
    pub symbol: String,
    pub no_park: bool,
    /// The foreign implementation needs no thread identity between calls.
    pub no_affinity: bool,
    /// A semicolon requests the conservative ownership model for this ABI.
    pub(crate) default_model: bool,
}

impl ForeignBinding {
    pub(crate) fn pins_task(&self) -> bool {
        !self.runtime && !self.no_affinity
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct FnDef {
    pub name: String,
    pub selector: Option<ReceiverSelector>,
    pub foreign: Option<ForeignBinding>,
    pub name_span: Span,
    pub generics: Vec<GenericParam>,
    pub params: Vec<Parameter>,
    pub result: Type,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct GenDef {
    pub name: String,
    pub selector: Option<ReceiverSelector>,
    pub name_span: Span,
    pub generics: Vec<GenericParam>,
    pub params: Vec<Parameter>,
    /// The declared yielded type, not the constructor's return type.
    pub yielded: Type,
    pub body: Block,
    pub span: Span,
}

/// A source type.
#[derive(Debug, Clone, PartialEq)]
pub struct Type {
    pub kind: TypeKind,
    pub span: Span,
    /// Vacancy metadata on a callable parameter type, as in `fn(vacant &mut T)`.
    pub vacant: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub enum TypeKind {
    Primitive(PrimitiveType),
    Dyn(PathType),
    /// Resolved generator identity and yield type, inferred or named with `Frame<G>`.
    GeneratorFrame {
        /// Source identity survives monomorphization of a constrained generator.
        identity: Box<Type>,
        generator: String,
        arguments: Vec<Type>,
        yielded: Box<Type>,
    },
    Path(PathType),
    Tuple(Vec<Type>),
    InlineArray {
        element: Box<Type>,
        length: IntLiteral,
        length_span: Span,
    },
    Slice(Box<Type>),
    Reference {
        mutable: bool,
        target: Box<Type>,
    },
    Function {
        params: Vec<Type>,
        result: Box<Type>,
    },
    Invalid,
}

#[derive(Debug, Clone, PartialEq)]
pub struct PathType {
    pub segments: Vec<TypePathSegment>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct TypePathSegment {
    pub name: String,
    pub name_span: Span,
    pub args: Vec<Type>,
    pub args_span: Option<Span>,
}

/// A block of statements. The final expression, when present, is the last
/// [`StmtKind::Expr`] with `semicolon == false`.
#[derive(Debug, Clone, PartialEq)]
pub struct Block {
    /// A function's entry checks precede its brace-delimited statements.
    pub stmts: Vec<Stmt>,
    /// The source block itself, excluding any checks in the signature.
    pub span: Span,
    /// True if parsing or binding failed in this block. The driver can
    /// retain the signature but omit the statements of an invalid body.
    pub invalid: bool,
}

impl Block {
    /// The header clauses, in execution order.
    pub fn requirements(&self) -> impl Iterator<Item = &Expr> {
        self.stmts.iter().map_while(|stmt| match &stmt.kind {
            StmtKind::Expr { expr, .. }
                if matches!(expr.kind, ExprKind::Proof(ProofKind::Requires, _)) =>
            {
                Some(expr)
            }
            _ => None,
        })
    }

    /// Parameters are in scope in the header checks and in the body.
    pub fn parameter_scope(&self) -> Span {
        let mut scope = self.span;
        if let Some(first) = self.requirements().next() {
            scope.start = first.span.start;
        }
        scope
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum StmtKind {
    Let(LetStmt),
    Assign(AssignStmt),
    Drop(Expr),
    Yield(Option<Expr>),
    Return(Option<Expr>),
    Break,
    Continue,
    Expr { expr: Expr, semicolon: bool },
    Block(Block),
    Invalid,
}

#[derive(Debug, Clone, PartialEq)]
pub struct LetStmt {
    pub pattern: Pattern,
    pub ty: Option<Type>,
    pub init: Option<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CompoundOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
}

#[derive(Debug, Clone, PartialEq)]
pub struct AssignStmt {
    pub target: Expr,
    pub op: Option<CompoundOp>,
    pub op_span: Span,
    pub value: Expr,
    pub span: Span,
}

/// An expression.
#[derive(Debug, Clone, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

/// The proof obligation selected by a source marker.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProofKind {
    Assert,
    LocalAssert,
    Requires,
    Reach,
    LocalReach,
}

impl ProofKind {
    pub fn keyword(self) -> Keyword {
        match self {
            Self::Assert => Keyword::ProofAssert,
            Self::LocalAssert => Keyword::LocalAssert,
            Self::Requires => Keyword::Requires,
            Self::Reach => Keyword::ProofReach,
            Self::LocalReach => Keyword::LocalReach,
        }
    }

    pub fn is_reach(self) -> bool {
        matches!(self, Self::Reach | Self::LocalReach)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum ExprKind {
    Int(IntLiteral),
    Float(FloatLiteral),
    String(StringLiteral),
    Bool(bool),
    Path(PathExpr),
    Tuple(Vec<Expr>),
    Array(Vec<Expr>),
    Record(RecordExpr),
    Block(Block),
    UnsafeBlock(Block),
    /// Only reach markers omit the condition.
    Proof(ProofKind, Option<Box<Expr>>),
    If(Box<IfExpr>),
    Match(Box<MatchExpr>),
    While(Box<WhileExpr>),
    For(Box<ForExpr>),
    Closure(Box<ClosureExpr>),
    Unary(UnaryExpr),
    Binary(BinaryExpr),
    Call(CallExpr),
    Field(FieldExpr),
    Index(IndexExpr),
    Slice(SliceExpr),
    Generic(GenericExpr),
    Cast(CastExpr),
    Try(Box<Expr>),
    Paren(Box<Expr>),
    Invalid,
}

#[derive(Debug, Clone, PartialEq)]
pub struct PathExpr {
    pub segments: Vec<PathExprSegment>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct PathExprSegment {
    pub name: String,
    pub name_span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct RecordExpr {
    pub path: Box<Expr>,
    pub fields: Vec<RecordField>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct RecordField {
    pub name: String,
    pub name_span: Span,
    pub value: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct IfExpr {
    pub condition: Box<Expr>,
    pub then_branch: Block,
    pub else_branch: Option<ElseBranch>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ElseBranch {
    Block(Block),
    If(Box<IfExpr>),
}

impl ElseBranch {
    pub fn span(&self) -> Span {
        match self {
            ElseBranch::Block(block) => block.span,
            ElseBranch::If(if_expr) => if_expr.span,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct MatchExpr {
    pub operand: Box<Expr>,
    pub arms: Vec<MatchArm>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub body: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct WhileExpr {
    pub condition: Box<Expr>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ForExpr {
    pub pattern: Pattern,
    pub iter: Box<Expr>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ClosureParam {
    pub name: String,
    pub name_span: Span,
    pub mutable: bool,
    pub vacant: bool,
    pub ty: Option<Type>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Capture {
    pub name: String,
    pub name_span: Span,
    pub ty: Option<Type>,
    pub init: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ClosureExpr {
    pub params: Vec<ClosureParam>,
    pub captures: Vec<Capture>,
    pub body: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UnaryOp {
    Move,
    Ref,
    RefMut,
    /// Reborrow a lowered exclusive interface view during method dispatch.
    ReborrowView,
    Deref,
    Not,
    BitNot,
    Neg,
    Pos,
}

#[derive(Debug, Clone, PartialEq)]
pub struct UnaryExpr {
    pub op: UnaryOp,
    pub op_span: Span,
    pub expr: Box<Expr>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BinOp {
    Mul,
    Div,
    Rem,
    Add,
    Sub,
    Shl,
    Shr,
    BitAnd,
    BitXor,
    BitOr,
    Range,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

/// The syntactic role distinguishes operations that share a spelling.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Operator {
    Unary(UnaryOp),
    Binary(BinOp),
    Compound(CompoundOp),
}

impl Operator {
    pub const fn spelling(self) -> &'static str {
        use Operator::*;
        match self {
            Unary(UnaryOp::Move) => "move",
            Unary(UnaryOp::RefMut | UnaryOp::ReborrowView) => "&mut",
            Unary(UnaryOp::Ref) | Binary(BinOp::BitAnd) => "&",
            Unary(UnaryOp::Deref) | Binary(BinOp::Mul) => "*",
            Unary(UnaryOp::Not) => "!",
            Unary(UnaryOp::BitNot) => "~",
            Unary(UnaryOp::Neg) | Binary(BinOp::Sub) => "-",
            Unary(UnaryOp::Pos) | Binary(BinOp::Add) => "+",
            Binary(BinOp::Div) => "/",
            Binary(BinOp::Rem) => "%",
            Binary(BinOp::Shl) => "<<",
            Binary(BinOp::Shr) => ">>",
            Binary(BinOp::BitXor) => "^",
            Binary(BinOp::BitOr) => "|",
            Binary(BinOp::Range) => "..",
            Binary(BinOp::Eq) => "==",
            Binary(BinOp::Ne) => "!=",
            Binary(BinOp::Lt) => "<",
            Binary(BinOp::Le) => "<=",
            Binary(BinOp::Gt) => ">",
            Binary(BinOp::Ge) => ">=",
            Binary(BinOp::And) => "&&",
            Binary(BinOp::Or) => "||",
            Compound(CompoundOp::Add) => "+=",
            Compound(CompoundOp::Sub) => "-=",
            Compound(CompoundOp::Mul) => "*=",
            Compound(CompoundOp::Div) => "/=",
            Compound(CompoundOp::Rem) => "%=",
            Compound(CompoundOp::BitAnd) => "&=",
            Compound(CompoundOp::BitOr) => "|=",
            Compound(CompoundOp::BitXor) => "^=",
            Compound(CompoundOp::Shl) => "<<=",
            Compound(CompoundOp::Shr) => ">>=",
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct BinaryExpr {
    pub op: BinOp,
    pub op_span: Span,
    pub lhs: Box<Expr>,
    pub rhs: Box<Expr>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CallArg {
    pub vacant: bool,
    pub expr: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CallExpr {
    pub callee: Box<Expr>,
    pub args: Vec<CallArg>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum FieldName {
    Named { name: String, span: Span },
    Index { index: u32, span: Span },
}

impl FieldName {
    pub fn span(&self) -> Span {
        match self {
            FieldName::Named { span, .. } | FieldName::Index { span, .. } => *span,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct FieldExpr {
    pub base: Box<Expr>,
    pub field: FieldName,
    pub qualifier: Vec<PathExprSegment>,
    /// Module-visible callable declarations that expose this selector.
    /// Single-file programs use all declarations in the file.
    pub candidates: Option<Vec<String>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct IndexExpr {
    pub base: Box<Expr>,
    pub index: Box<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct SliceExpr {
    pub base: Box<Expr>,
    pub start: Option<Box<Expr>>,
    pub end: Option<Box<Expr>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct GenericExpr {
    pub base: Box<Expr>,
    pub args: Vec<Type>,
    pub args_span: Span,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CastExpr {
    pub expr: Box<Expr>,
    /// `None` when the token after `as` was not a numeric primitive type.
    pub target: Option<PrimitiveType>,
    pub target_span: Span,
    pub span: Span,
}

/// A pattern. Every record field is explicit in written order.
#[derive(Debug, Clone, PartialEq)]
pub struct Pattern {
    pub kind: PatternKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum PatternKind {
    Wildcard,
    Binding {
        name: String,
        mutable: bool,
        name_span: Span,
    },
    Literal(PatternLiteral),
    Tuple(Vec<Pattern>),
    Struct {
        path: PathExpr,
        fields: Vec<PatternField>,
    },
    Variant {
        path: PathExpr,
        payload: Option<Vec<Pattern>>,
    },
    Invalid,
}

#[derive(Debug, Clone, PartialEq)]
pub enum PatternLiteral {
    Int {
        negative: bool,
        literal: IntLiteral,
    },
    Float {
        negative: bool,
        literal: FloatLiteral,
    },
    String(StringLiteral),
    Bool(bool),
}

#[derive(Debug, Clone, PartialEq)]
pub struct PatternField {
    pub name: String,
    pub name_span: Span,
    pub pattern: Pattern,
    pub span: Span,
}
