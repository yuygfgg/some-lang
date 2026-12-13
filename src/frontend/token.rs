//! Tokens produced by the lexer.
//!
//! A token carries a [`Span`] into the source file and a [`TokenKind`]. Literal
//! tokens retain their source spelling and, when well formed, a decoded value.
//! The parser re-derives the final literal shape from these values; type
//! selection happens later, if at all.

use crate::ids::Span;

/// One lexical token.
#[derive(Debug, Clone, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

impl Token {
    pub fn new(kind: TokenKind, span: Span) -> Self {
        Self { kind, span }
    }
}

/// Radix of an integer literal.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntBase {
    Decimal,
    Hex,
    Binary,
}

/// An integer literal with its source spelling and decoded value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntLiteral {
    /// Source text exactly as written, including any radix prefix and
    /// underscores.
    pub spelling: String,
    /// Decoded value, or `None` when the literal was rejected.
    pub value: Option<u128>,
    pub base: IntBase,
}

impl IntLiteral {
    pub fn synthesized() -> Self {
        Self {
            spelling: String::new(),
            value: None,
            base: IntBase::Decimal,
        }
    }
}

/// A decimal floating literal with its source spelling and decoded value.
#[derive(Debug, Clone, PartialEq)]
pub struct FloatLiteral {
    pub spelling: String,
    pub value: Option<f64>,
}

/// A string literal with its source spelling and decoded UTF-8 bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StringLiteral {
    /// Source text from the opening quote through the closing quote, when one
    /// was present.
    pub spelling: String,
    /// Decoded bytes. Invalid escapes are omitted; the lexer reports them.
    pub value: Vec<u8>,
}

/// Reserved words. Primitive type names are tracked separately.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Keyword {
    Interface,
    Impl,
    Dyn,
    Extern,
    Unsafe,
    Export,
    Import,
    As,
    Break,
    Continue,
    Drop,
    Else,
    Enum,
    False,
    Fn,
    For,
    Gen,
    If,
    In,
    Let,
    Match,
    Move,
    Mut,
    Return,
    Struct,
    True,
    Vacant,
    While,
    With,
    Yield,
}

impl Keyword {
    pub const fn as_str(self) -> &'static str {
        match self {
            Keyword::Interface => "interface",
            Keyword::Impl => "impl",
            Keyword::Dyn => "dyn",
            Keyword::Extern => "extern",
            Keyword::Unsafe => "unsafe",
            Keyword::As => "as",
            Keyword::Export => "export",
            Keyword::Import => "import",
            Keyword::Break => "break",
            Keyword::Continue => "continue",
            Keyword::Drop => "drop",
            Keyword::Else => "else",
            Keyword::Enum => "enum",
            Keyword::False => "false",
            Keyword::Fn => "fn",
            Keyword::For => "for",
            Keyword::Gen => "gen",
            Keyword::If => "if",
            Keyword::In => "in",
            Keyword::Let => "let",
            Keyword::Match => "match",
            Keyword::Move => "move",
            Keyword::Mut => "mut",
            Keyword::Return => "return",
            Keyword::Struct => "struct",
            Keyword::True => "true",
            Keyword::Vacant => "vacant",
            Keyword::While => "while",
            Keyword::With => "with",
            Keyword::Yield => "yield",
        }
    }
}

/// Primitive type names. These identifiers are reserved.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PrimitiveType {
    Bool,
    Void,
    Never,
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    Usize,
    F32,
    F64,
}

impl PrimitiveType {
    pub const fn as_str(self) -> &'static str {
        match self {
            PrimitiveType::Bool => "bool",
            PrimitiveType::Void => "void",
            PrimitiveType::Never => "never",
            PrimitiveType::I8 => "i8",
            PrimitiveType::I16 => "i16",
            PrimitiveType::I32 => "i32",
            PrimitiveType::I64 => "i64",
            PrimitiveType::U8 => "u8",
            PrimitiveType::U16 => "u16",
            PrimitiveType::U32 => "u32",
            PrimitiveType::U64 => "u64",
            PrimitiveType::Usize => "usize",
            PrimitiveType::F32 => "f32",
            PrimitiveType::F64 => "f64",
        }
    }

    /// A concrete numeric type usable as an `as` conversion target.
    pub const fn is_numeric(self) -> bool {
        matches!(
            self,
            PrimitiveType::I8
                | PrimitiveType::I16
                | PrimitiveType::I32
                | PrimitiveType::I64
                | PrimitiveType::U8
                | PrimitiveType::U16
                | PrimitiveType::U32
                | PrimitiveType::U64
                | PrimitiveType::Usize
                | PrimitiveType::F32
                | PrimitiveType::F64
        )
    }
}

/// The complete lexical vocabulary.
#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    Ident(String),
    Int(IntLiteral),
    Float(FloatLiteral),
    Str(StringLiteral),
    /// Opaque transformation input. The inner span excludes its delimiters.
    Fragment(Span),
    /// Extra ASCII punctuation permitted only by the fragment lexer.
    Punct(u8),
    Keyword(Keyword),
    Primitive(PrimitiveType),

    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Semi,
    Colon,
    ColonColon,
    Arrow,
    FatArrow,
    Dot,
    DotDot,
    Eq,
    EqEq,
    NotEq,
    Lt,
    LtEq,
    Gt,
    GtEq,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    AmpAmp,
    Pipe,
    PipePipe,
    Caret,
    Bang,
    Tilde,
    Shl,
    Shr,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    AmpEq,
    PipeEq,
    CaretEq,
    ShlEq,
    ShrEq,
    Question,
    At,

    Eof,
}

impl TokenKind {
    /// Human-readable description used in diagnostics.
    pub fn describe(&self) -> String {
        match self {
            TokenKind::Ident(name) => format!("identifier `{name}`"),
            TokenKind::Int(literal) => format!("integer literal `{}`", literal.spelling),
            TokenKind::Float(literal) => format!("float literal `{}`", literal.spelling),
            TokenKind::Str(_) => "string literal".to_owned(),
            TokenKind::Fragment(_) => "transformation input".to_owned(),
            TokenKind::Punct(byte) => format!("`{}`", char::from(*byte)),
            TokenKind::Keyword(keyword) => format!("keyword `{}`", keyword.as_str()),
            TokenKind::Primitive(primitive) => format!("type name `{}`", primitive.as_str()),
            TokenKind::LParen => "`(`".to_owned(),
            TokenKind::RParen => "`)`".to_owned(),
            TokenKind::LBrace => "`{`".to_owned(),
            TokenKind::RBrace => "`}`".to_owned(),
            TokenKind::LBracket => "`[`".to_owned(),
            TokenKind::RBracket => "`]`".to_owned(),
            TokenKind::Comma => "`,`".to_owned(),
            TokenKind::Semi => "`;`".to_owned(),
            TokenKind::Colon => "`:`".to_owned(),
            TokenKind::ColonColon => "`::`".to_owned(),
            TokenKind::Arrow => "`->`".to_owned(),
            TokenKind::FatArrow => "`=>`".to_owned(),
            TokenKind::Dot => "`.`".to_owned(),
            TokenKind::DotDot => "`..`".to_owned(),
            TokenKind::Eq => "`=`".to_owned(),
            TokenKind::EqEq => "`==`".to_owned(),
            TokenKind::NotEq => "`!=`".to_owned(),
            TokenKind::Lt => "`<`".to_owned(),
            TokenKind::LtEq => "`<=`".to_owned(),
            TokenKind::Gt => "`>`".to_owned(),
            TokenKind::GtEq => "`>=`".to_owned(),
            TokenKind::Plus => "`+`".to_owned(),
            TokenKind::Minus => "`-`".to_owned(),
            TokenKind::Star => "`*`".to_owned(),
            TokenKind::Slash => "`/`".to_owned(),
            TokenKind::Percent => "`%`".to_owned(),
            TokenKind::Amp => "`&`".to_owned(),
            TokenKind::AmpAmp => "`&&`".to_owned(),
            TokenKind::Pipe => "`|`".to_owned(),
            TokenKind::PipePipe => "`||`".to_owned(),
            TokenKind::Caret => "`^`".to_owned(),
            TokenKind::Bang => "`!`".to_owned(),
            TokenKind::Tilde => "`~`".to_owned(),
            TokenKind::Shl => "`<<`".to_owned(),
            TokenKind::Shr => "`>>`".to_owned(),
            TokenKind::PlusEq => "`+=`".to_owned(),
            TokenKind::MinusEq => "`-=`".to_owned(),
            TokenKind::StarEq => "`*=`".to_owned(),
            TokenKind::SlashEq => "`/=`".to_owned(),
            TokenKind::PercentEq => "`%=`".to_owned(),
            TokenKind::AmpEq => "`&=`".to_owned(),
            TokenKind::PipeEq => "`|=`".to_owned(),
            TokenKind::CaretEq => "`^=`".to_owned(),
            TokenKind::ShlEq => "`<<=`".to_owned(),
            TokenKind::ShrEq => "`>>=`".to_owned(),
            TokenKind::Question => "`?`".to_owned(),
            TokenKind::At => "`@`".to_owned(),
            TokenKind::Eof => "end of file".to_owned(),
        }
    }

    pub const fn is_ident(&self) -> bool {
        matches!(self, TokenKind::Ident(_))
    }
}
