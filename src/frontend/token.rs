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

/// An unsigned decimal floating literal with its source spelling.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FloatLiteral {
    pub spelling: String,
    pub value: Option<FloatLiteralInfo>,
}

impl FloatLiteral {
    pub(crate) fn signed_value(&self, negative: bool) -> Option<FloatLiteralInfo> {
        let value = self.value?;
        if negative {
            Some(FloatLiteralInfo {
                f32_bits: (-f32::from_bits(value.f32_bits)).to_bits(),
                f64_bits: (-f64::from_bits(value.f64_bits)).to_bits(),
            })
        } else {
            Some(value)
        }
    }
}

/// Type inference selects one of these independently rounded values.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FloatLiteralInfo {
    pub f32_bits: u32,
    pub f64_bits: u64,
}

impl std::str::FromStr for FloatLiteralInfo {
    type Err = std::num::ParseFloatError;

    fn from_str(decimal: &str) -> Result<Self, Self::Err> {
        // Rounding to f64 first can turn a nearby decimal into an exact f32 midpoint.
        Ok(Self {
            f32_bits: decimal.parse::<f32>()?.to_bits(),
            f64_bits: decimal.parse::<f64>()?.to_bits(),
        })
    }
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

// The lexer, diagnostics and completion lists must agree on every spelling.
macro_rules! words {
    ($(#[$doc:meta])* $name:ident { $($variant:ident => $text:literal,)* }) => {
        $(#[$doc])*
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum $name {
            $($variant,)*
        }

        impl $name {
            pub const ALL: &'static [Self] = &[$(Self::$variant,)*];

            pub const fn as_str(self) -> &'static str {
                match self {
                    $(Self::$variant => $text,)*
                }
            }

            pub(super) fn from_spelling(word: &str) -> Option<Self> {
                match word {
                    $($text => Some(Self::$variant),)*
                    _ => None,
                }
            }
        }
    };
}

words! {
    /// Reserved words, excluding primitive types.
    Keyword {
        Interface => "interface",
        Impl => "impl",
        Dyn => "dyn",
        Extern => "extern",
        Unsafe => "unsafe",
        Requires => "requires",
        As => "as",
        Export => "export",
        Import => "import",
        Break => "break",
        Continue => "continue",
        Drop => "drop",
        Else => "else",
        Enum => "enum",
        False => "false",
        Fn => "fn",
        For => "for",
        Gen => "gen",
        If => "if",
        In => "in",
        Let => "let",
        Match => "match",
        Move => "move",
        Mut => "mut",
        Return => "return",
        Struct => "struct",
        True => "true",
        Vacant => "vacant",
        While => "while",
        With => "with",
        Yield => "yield",
    }
}

words! {
    /// Reserved primitive type names.
    PrimitiveType {
        Bool => "bool",
        Void => "void",
        Never => "never",
        I8 => "i8",
        I16 => "i16",
        I32 => "i32",
        I64 => "i64",
        U8 => "u8",
        U16 => "u16",
        U32 => "u32",
        U64 => "u64",
        Usize => "usize",
        F32 => "f32",
        F64 => "f64",
    }
}

impl PrimitiveType {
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
    Hash,
    Backtick,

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
            TokenKind::Hash => "`#`".to_owned(),
            TokenKind::Backtick => "backtick".to_owned(),
            TokenKind::Eof => "end of file".to_owned(),
        }
    }

    pub const fn is_ident(&self) -> bool {
        matches!(self, TokenKind::Ident(_))
    }
}
