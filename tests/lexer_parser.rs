use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use some_lang::diagnostic::{Diagnostic, DiagnosticCode, SyntaxCode};
use some_lang::frontend::ast::{
    BinOp, Block, Capture, ClosureParam, ElseBranch, Expr, ExprKind, FieldName, File, GenericParam,
    Item, ItemKind, Pattern, PatternKind, PatternLiteral, ProofKind, Stmt, StmtKind, Type,
    TypeKind, UnaryOp, VariantPayload,
};
use some_lang::frontend::token::{IntBase, Keyword, PrimitiveType, TokenKind};
use some_lang::frontend::{lex, parse_source, ParseOutput};
use some_lang::ids::FileId;
use some_lang::source::SourceMap;

fn parse(name: &str, text: &str) -> (SourceMap, FileId, ParseOutput) {
    let mut sources = SourceMap::new();
    let file = sources.add_file(name, text).unwrap();
    let output = parse_source(file, text);
    (sources, file, output)
}

fn diagnostics_text(sources: &SourceMap, output: &ParseOutput) -> String {
    output
        .diagnostics
        .iter()
        .map(|diagnostic| diagnostic.render_plain(sources))
        .collect::<String>()
}

fn assert_clean(name: &str, text: &str) -> ParseOutput {
    let (sources, _file, output) = parse(name, text);
    assert!(
        output.diagnostics.is_empty(),
        "unexpected diagnostics in {name}:\n{}",
        diagnostics_text(&sources, &output)
    );
    output
}

fn workspace_path(relative: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(relative)
}

fn read_fixture(name: &str) -> String {
    fs::read_to_string(workspace_path(&format!("tests/cases/parse/{name}")))
        .unwrap_or_else(|error| panic!("cannot read fixture {name}: {error}"))
}

fn lex_kinds(text: &str) -> (Vec<TokenKind>, Vec<Diagnostic>) {
    let mut sources = SourceMap::new();
    let file = sources.add_file("lex.lang", text).unwrap();
    let output = lex(file, text);
    (
        output.tokens.into_iter().map(|token| token.kind).collect(),
        output.diagnostics,
    )
}

// ---------------------------------------------------------------------------
// Lexer
// ---------------------------------------------------------------------------

#[test]
fn lexes_every_operator_with_longest_match() {
    let text = "( ) { } [ ] , ; : :: -> => . .. = == != < <= > >= + - * / % & && | || ^ ! ~ << >> += -= *= /= %= &= |= ^= <<= >>= ? @ `";
    let (kinds, diagnostics) = lex_kinds(text);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let expected = vec![
        TokenKind::LParen,
        TokenKind::RParen,
        TokenKind::LBrace,
        TokenKind::RBrace,
        TokenKind::LBracket,
        TokenKind::RBracket,
        TokenKind::Comma,
        TokenKind::Semi,
        TokenKind::Colon,
        TokenKind::ColonColon,
        TokenKind::Arrow,
        TokenKind::FatArrow,
        TokenKind::Dot,
        TokenKind::DotDot,
        TokenKind::Eq,
        TokenKind::EqEq,
        TokenKind::NotEq,
        TokenKind::Lt,
        TokenKind::LtEq,
        TokenKind::Gt,
        TokenKind::GtEq,
        TokenKind::Plus,
        TokenKind::Minus,
        TokenKind::Star,
        TokenKind::Slash,
        TokenKind::Percent,
        TokenKind::Amp,
        TokenKind::AmpAmp,
        TokenKind::Pipe,
        TokenKind::PipePipe,
        TokenKind::Caret,
        TokenKind::Bang,
        TokenKind::Tilde,
        TokenKind::Shl,
        TokenKind::Shr,
        TokenKind::PlusEq,
        TokenKind::MinusEq,
        TokenKind::StarEq,
        TokenKind::SlashEq,
        TokenKind::PercentEq,
        TokenKind::AmpEq,
        TokenKind::PipeEq,
        TokenKind::CaretEq,
        TokenKind::ShlEq,
        TokenKind::ShrEq,
        TokenKind::Question,
        TokenKind::At,
        TokenKind::Backtick,
        TokenKind::Eof,
    ];
    assert_eq!(kinds, expected);
}

#[test]
fn lexes_reserved_words_and_primitive_types() {
    let reserved = "as break continue drop dyn else enum extern false fn for gen if impl in interface let local_assert local_reach match move mut proof_assert proof_reach requires return struct true unsafe vacant while with yield";
    let (kinds, diagnostics) = lex_kinds(reserved);
    assert!(diagnostics.is_empty());
    let keywords = [
        Keyword::As,
        Keyword::Break,
        Keyword::Continue,
        Keyword::Drop,
        Keyword::Dyn,
        Keyword::Else,
        Keyword::Enum,
        Keyword::Extern,
        Keyword::False,
        Keyword::Fn,
        Keyword::For,
        Keyword::Gen,
        Keyword::If,
        Keyword::Impl,
        Keyword::In,
        Keyword::Interface,
        Keyword::Let,
        Keyword::LocalAssert,
        Keyword::LocalReach,
        Keyword::Match,
        Keyword::Move,
        Keyword::Mut,
        Keyword::ProofAssert,
        Keyword::ProofReach,
        Keyword::Requires,
        Keyword::Return,
        Keyword::Struct,
        Keyword::True,
        Keyword::Unsafe,
        Keyword::Vacant,
        Keyword::While,
        Keyword::With,
        Keyword::Yield,
    ];
    for (kind, keyword) in kinds.iter().zip(keywords) {
        assert_eq!(kind, &TokenKind::Keyword(keyword));
    }

    let primitives = "bool void never i8 i16 i32 i64 u8 u16 u32 u64 usize f32 f64";
    let (kinds, diagnostics) = lex_kinds(primitives);
    assert!(diagnostics.is_empty());
    let primitives = [
        PrimitiveType::Bool,
        PrimitiveType::Void,
        PrimitiveType::Never,
        PrimitiveType::I8,
        PrimitiveType::I16,
        PrimitiveType::I32,
        PrimitiveType::I64,
        PrimitiveType::U8,
        PrimitiveType::U16,
        PrimitiveType::U32,
        PrimitiveType::U64,
        PrimitiveType::Usize,
        PrimitiveType::F32,
        PrimitiveType::F64,
    ];
    for (kind, primitive) in kinds.iter().zip(primitives) {
        assert_eq!(kind, &TokenKind::Primitive(primitive));
    }
}

#[test]
fn comments_are_non_nesting_and_line_comments_stop_at_newline() {
    let text = "// line comment\nlet x = 1; /* outer /* inner */ tail";
    let (kinds, diagnostics) = lex_kinds(text);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(kinds[0], TokenKind::Keyword(Keyword::Let));
    assert_eq!(kinds[1], TokenKind::Ident("x".to_owned()));
    assert_eq!(kinds[2], TokenKind::Eq);
    assert_eq!(kinds[3].describe(), "integer literal `1`");
    assert_eq!(kinds[4], TokenKind::Semi);
    assert_eq!(kinds[5], TokenKind::Ident("tail".to_owned()));
    assert_eq!(kinds[6], TokenKind::Eof);
}

#[test]
fn numbers_decode_and_ranges_stay_integer() {
    let text = "0 1_000 0xFF 0b1010_1010 1.5 2e3 0..4";
    let (kinds, diagnostics) = lex_kinds(text);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");

    let TokenKind::Int(zero) = &kinds[0] else {
        panic!("expected integer");
    };
    assert_eq!(zero.value, Some(0));
    assert_eq!(zero.base, IntBase::Decimal);

    let TokenKind::Int(thousand) = &kinds[1] else {
        panic!("expected integer");
    };
    assert_eq!(thousand.value, Some(1_000));
    assert_eq!(thousand.spelling, "1_000");

    let TokenKind::Int(hex) = &kinds[2] else {
        panic!("expected integer");
    };
    assert_eq!(hex.value, Some(255));
    assert_eq!(hex.base, IntBase::Hex);

    let TokenKind::Int(binary) = &kinds[3] else {
        panic!("expected integer");
    };
    assert_eq!(binary.value, Some(170));
    assert_eq!(binary.base, IntBase::Binary);

    let TokenKind::Float(fraction) = &kinds[4] else {
        panic!("expected float");
    };
    assert_eq!(fraction.value, Some(1.5));

    let TokenKind::Float(exponent) = &kinds[5] else {
        panic!("expected float");
    };
    assert_eq!(exponent.value, Some(2000.0));

    assert_eq!(
        kinds[6],
        TokenKind::Int(some_lang::frontend::token::IntLiteral {
            spelling: "0".to_owned(),
            value: Some(0),
            base: IntBase::Decimal,
        })
    );
    assert_eq!(kinds[7], TokenKind::DotDot);
    assert_eq!(
        kinds[8],
        TokenKind::Int(some_lang::frontend::token::IntLiteral {
            spelling: "4".to_owned(),
            value: Some(4),
            base: IntBase::Decimal,
        })
    );
}

#[test]
fn malformed_numbers_report_spans_and_never_panic() {
    for text in ["0x_FF", "0b102", "1__2", "1_", "0b", "12abc", "1e+"] {
        let mut sources = SourceMap::new();
        let file = sources.add_file("bad_number.lang", text).unwrap();
        let output = lex(file, text);
        assert_eq!(
            output.diagnostics.len(),
            1,
            "expected one diagnostic for {text:?}: {:?}",
            output.diagnostics
        );
        let diagnostic = &output.diagnostics[0];
        assert_eq!(
            diagnostic.code,
            DiagnosticCode::Syntax(SyntaxCode::MalformedLiteral)
        );
        assert_eq!(diagnostic.primary.start, 0);
        assert!(diagnostic.primary.end > 0);
        assert_eq!(sources.span_text(diagnostic.primary), Some(text));
    }
}

#[test]
fn string_escapes_decode_and_reject_invalid_forms() {
    let text = r#""a\n\r\t\0\"\\b""#;
    let (kinds, diagnostics) = lex_kinds(text);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let TokenKind::Str(literal) = &kinds[0] else {
        panic!("expected string");
    };
    assert_eq!(literal.value, b"a\n\r\t\0\"\\b");

    let mut sources = SourceMap::new();
    let invalid = r#""bad \q""#;
    let file = sources.add_file("escape.lang", invalid).unwrap();
    let output = lex(file, invalid);
    assert_eq!(output.diagnostics.len(), 1);
    assert_eq!(
        output.diagnostics[0].code,
        DiagnosticCode::Syntax(SyntaxCode::InvalidEscape)
    );
    assert_eq!(
        sources.span_text(output.diagnostics[0].primary),
        Some("\\q")
    );

    let unterminated = r#""oops"#;
    let file = sources.add_file("string.lang", unterminated).unwrap();
    let output = lex(file, unterminated);
    assert_eq!(output.diagnostics.len(), 1);
    assert_eq!(
        output.diagnostics[0].code,
        DiagnosticCode::Syntax(SyntaxCode::UnexpectedToken)
    );
    assert_eq!(output.diagnostics[0].primary.len(), 5);
}

#[test]
fn unterminated_block_comment_is_reported() {
    let text = "let x = 1; /* never closes";
    let mut sources = SourceMap::new();
    let file = sources.add_file("comment.lang", text).unwrap();
    let output = lex(file, text);
    assert_eq!(output.diagnostics.len(), 1);
    assert_eq!(
        output.diagnostics[0].code,
        DiagnosticCode::Syntax(SyntaxCode::UnterminatedComment)
    );
    assert_eq!(
        sources.span_text(output.diagnostics[0].primary),
        Some("/* never closes")
    );
}

#[test]
fn shift_right_is_one_token() {
    let (kinds, diagnostics) = lex_kinds("a >> b");
    assert!(diagnostics.is_empty());
    assert_eq!(kinds[1], TokenKind::Shr);
}

// ---------------------------------------------------------------------------
// Parser
// ---------------------------------------------------------------------------

#[test]
fn parses_examples_row_pipeline_with_zero_errors() {
    let path = workspace_path("examples/row_pipeline.lang");
    let text = fs::read_to_string(&path).unwrap();
    let output = assert_clean("row_pipeline.lang", &text);
    assert!(output.file.items.len() >= 15);
    assert!(output
        .file
        .items
        .iter()
        .all(|item| !matches!(item.kind, ItemKind::Invalid)));
}

#[test]
fn parses_section_13_syntax_fixture() {
    let text = read_fixture("valid_complex.lang");
    let output = assert_clean("valid_complex.lang", &text);
    let fn_count = output
        .file
        .items
        .iter()
        .filter(|item| matches!(item.kind, ItemKind::Fn(_)))
        .count();
    let gen_count = output
        .file
        .items
        .iter()
        .filter(|item| matches!(item.kind, ItemKind::Gen(_)))
        .count();
    assert!(fn_count >= 10);
    assert!(gen_count >= 2);
    let mut tags = Tags::default();
    collect_file(&output.file, &mut tags);
    assert!(tags.0.contains("if.condition.record.field"));
}

#[test]
fn type_parser_splits_shift_right_only_in_type_lists() {
    let text = r#"
fn id<T>(x: T) -> T { x }
fn main() -> void {
    let a = id::<Array<Array<i64>>>(1);
    let b = 1 >> 2;
    let c = id::<i64>(1) < 2;
    let d: Result<Array<i64>, (i64, bool)> = Result::Ok(1);
}
"#;
    let output = assert_clean("split.lang", text);
    let ItemKind::Fn(main) = &output.file.items[1].kind else {
        panic!("expected function");
    };
    let StmtKind::Let(first) = &main.body.stmts[0].kind else {
        panic!("expected let");
    };
    let init = first.init.as_ref().unwrap();
    assert!(matches!(init.kind, ExprKind::Call(_)));
    let StmtKind::Let(second) = &main.body.stmts[1].kind else {
        panic!("expected let");
    };
    assert!(matches!(
        second.init.as_ref().unwrap().kind,
        ExprKind::Binary(_)
    ));
}

#[test]
fn type_closers_and_assignments_keep_their_own_spans_without_spaces() {
    let text = "fn f() -> void { let @x:Box<Box<i64>>=boxed(boxed(0)); **x=1; **x>>=2; }";
    let parsed = assert_clean("tight.lang", text);
    let ItemKind::Fn(f) = &parsed.file.items[0].kind else {
        panic!()
    };
    let StmtKind::Let(binding) = &f.body.stmts[0].kind else {
        panic!()
    };
    let spelling = |s: some_lang::ids::Span| &text[s.start as usize..s.end as usize];
    assert_eq!(spelling(binding.ty.as_ref().unwrap().span), "Box<Box<i64>>");
    for (statement, op) in f.body.stmts[1..].iter().zip(["=", ">>="]) {
        let StmtKind::Assign(a) = &statement.kind else {
            panic!()
        };
        assert_eq!(spelling(a.op_span), op);
    }
    assert_eq!(binary(&first_let_expr("f::<T>==g")).op, BinOp::Eq);
    assert_eq!(binary(&first_let_expr("f::<T>>>n")).op, BinOp::Shr);
}

fn first_let_expr(text: &str) -> Expr {
    let source = format!("fn test() -> void {{ let value = {text}; }}");
    let output = assert_clean("expr.lang", &source);
    let ItemKind::Fn(function) = &output.file.items[0].kind else {
        panic!("expected function");
    };
    let StmtKind::Let(let_stmt) = &function.body.stmts[0].kind else {
        panic!("expected let");
    };
    let_stmt.init.as_ref().unwrap().clone()
}

fn binary(expr: &Expr) -> &some_lang::frontend::ast::BinaryExpr {
    match &expr.kind {
        ExprKind::Binary(binary) => binary,
        other => panic!("expected binary, found {other:?}"),
    }
}

fn atomic_name(expr: &Expr) -> &str {
    match &expr.kind {
        ExprKind::Path(path) => &path.segments[0].name,
        other => panic!("expected path, found {other:?}"),
    }
}

#[test]
fn named_infix_calls_preserve_precedence_paths_and_argument_order() {
    fn call(e: &Expr) -> &some_lang::frontend::ast::CallExpr {
        let ExprKind::Call(call) = &e.kind else {
            panic!("{e:?}")
        };
        assert_eq!(call.args.len(), 2);
        call
    }

    let expr = first_let_expr("a + b`dot`c * d `cross` e > n && ok");
    assert_eq!(binary(&expr).op, BinOp::And);
    let test = binary(&binary(&expr).lhs);
    assert_eq!(test.op, BinOp::Gt);
    let outer = call(&test.lhs);
    assert_eq!(atomic_name(&outer.callee), "cross");
    assert_eq!(atomic_name(&outer.args[1].expr), "e");
    let inner = call(&outer.args[0].expr);
    assert_eq!(atomic_name(&inner.callee), "dot");
    assert_eq!(binary(&inner.args[0].expr).op, BinOp::Add);
    assert_eq!(binary(&inner.args[1].expr).op, BinOp::Mul);

    let expr = first_let_expr("a..b ` /* scope */ geom::dot::<Array<i64>> ` -c");
    let qualified = call(&expr);
    assert_eq!(binary(&qualified.args[0].expr).op, BinOp::Range);
    assert!(matches!(qualified.args[1].expr.kind, ExprKind::Unary(_)));
    let ExprKind::Generic(g) = &qualified.callee.kind else {
        panic!()
    };
    assert_eq!(g.args.len(), 1);
    let ExprKind::Path(path) = &g.base.kind else {
        panic!()
    };
    assert_eq!(path.segments[0].name, "geom");
    assert_eq!(path.segments[1].name, "dot");
}

#[test]
fn named_infix_errors_stay_in_the_enclosing_body() {
    for expr in [
        "a func b",
        "a`func b",
        "a`",
        "a`func",
        "a``b",
        "a`_`b",
        "a`if`b",
        "a`+`b",
        "a`x.y`b",
        "a`x::`b",
        "a`func`",
        "a`f`b<c<d",
    ] {
        let text = format!("fn broken() -> void {{ let _ = {expr}; }} fn next() -> void {{}}");
        let parsed = parse_source(FileId::from_u32(0), &text);
        assert!(parsed.has_errors(), "{text}");
        if expr.contains('`') {
            assert_eq!(
                parsed.diagnostics.len(),
                1,
                "{text}: {:?}",
                parsed.diagnostics
            );
        }
        assert!(
            parsed.declarations_valid,
            "{expr}: {:?}",
            parsed.diagnostics
        );
        assert!(
            matches!(&parsed.file.items[1].kind, ItemKind::Fn(f) if f.name == "next" && !f.body.invalid)
        );
    }
}

#[test]
fn precedence_and_associativity_are_exact() {
    let expr = first_let_expr("a + b * c");
    let top = binary(&expr);
    assert_eq!(top.op, BinOp::Add);
    assert_eq!(atomic_name(&top.lhs), "a");
    assert_eq!(binary(&top.rhs).op, BinOp::Mul);

    let expr = first_let_expr("a - b - c");
    let top = binary(&expr);
    assert_eq!(top.op, BinOp::Sub);
    assert_eq!(binary(&top.lhs).op, BinOp::Sub);

    let expr = first_let_expr("-x as f64");
    let ExprKind::Cast(cast) = &expr.kind else {
        panic!("expected cast");
    };
    assert_eq!(cast.target, Some(PrimitiveType::F64));
    assert!(matches!(
        cast.expr.kind,
        ExprKind::Unary(some_lang::frontend::ast::UnaryExpr {
            op: UnaryOp::Neg,
            ..
        })
    ));

    let expr = first_let_expr("x as f64 / y");
    let top = binary(&expr);
    assert_eq!(top.op, BinOp::Div);
    assert!(matches!(top.lhs.kind, ExprKind::Cast(_)));

    let expr = first_let_expr("a << b + c");
    let top = binary(&expr);
    assert_eq!(top.op, BinOp::Shl);
    assert_eq!(binary(&top.rhs).op, BinOp::Add);

    let expr = first_let_expr("a & b == c");
    let top = binary(&expr);
    assert_eq!(top.op, BinOp::Eq);
    assert_eq!(binary(&top.lhs).op, BinOp::BitAnd);

    let expr = first_let_expr("a || b && c");
    let top = binary(&expr);
    assert_eq!(top.op, BinOp::Or);
    assert_eq!(binary(&top.rhs).op, BinOp::And);

    let expr = first_let_expr("a as i64 >> b");
    let top = binary(&expr);
    assert_eq!(top.op, BinOp::Shr);
    assert!(matches!(top.lhs.kind, ExprKind::Cast(_)));

    let expr = first_let_expr("- -x");
    let ExprKind::Unary(outer) = &expr.kind else {
        panic!("expected unary");
    };
    assert_eq!(outer.op, UnaryOp::Neg);
    assert!(matches!(
        outer.expr.kind,
        ExprKind::Unary(some_lang::frontend::ast::UnaryExpr {
            op: UnaryOp::Neg,
            ..
        })
    ));
}

#[test]
fn closure_pipes_coexist_with_boolean_or() {
    let text = r#"
fn main() -> void {
    let empty = || 1;
    let choose = |left: bool, right: bool| left || right;
    let value = true || false;
}
"#;
    let output = assert_clean("pipes.lang", text);
    let ItemKind::Fn(main) = &output.file.items[0].kind else {
        panic!("expected function");
    };
    let StmtKind::Let(empty) = &main.body.stmts[0].kind else {
        panic!("expected let");
    };
    assert!(matches!(
        empty.init.as_ref().unwrap().kind,
        ExprKind::Closure(_)
    ));
    let StmtKind::Let(choose) = &main.body.stmts[1].kind else {
        panic!("expected let");
    };
    let ExprKind::Closure(closure) = &choose.init.as_ref().unwrap().kind else {
        panic!("expected closure");
    };
    assert_eq!(closure.params.len(), 2);
    let StmtKind::Let(value) = &main.body.stmts[2].kind else {
        panic!("expected let");
    };
    let ExprKind::Binary(binary) = &value.init.as_ref().unwrap().kind else {
        panic!("expected binary or");
    };
    assert_eq!(binary.op, BinOp::Or);
}

#[test]
fn non_chaining_comparisons_and_ranges_report_errors() {
    for text in ["a < b < c", "a..b..c"] {
        let source = format!("fn test() -> void {{ let value = {text}; }}");
        let (sources, _file, output) = parse("chain.lang", &source);
        assert!(!output.diagnostics.is_empty(), "{text}");
        let ItemKind::Fn(function) = &output.file.items[0].kind else {
            panic!("expected function");
        };
        assert!(function.body.invalid);
        assert!(sources.span_text(output.diagnostics[0].primary).is_some());
    }
}

#[test]
fn error_recovery_reports_multiple_errors_and_flags_the_body() {
    let text = r#"
fn broken() -> void {
    let first = ;
    let second = 2
    let third = ;
}
"#;
    let (sources, _file, output) = parse("recovery.lang", text);
    assert!(
        output.diagnostics.len() >= 2,
        "{}",
        diagnostics_text(&sources, &output)
    );
    let ItemKind::Fn(function) = &output.file.items[0].kind else {
        panic!("expected function");
    };
    assert!(function.body.invalid);
}

#[test]
fn cast_to_non_numeric_type_is_rejected() {
    let source = "fn test() -> void { let value = x as bool; }";
    let (sources, _file, output) = parse("cast.lang", source);
    assert!(!output.diagnostics.is_empty());
    let ItemKind::Fn(function) = &output.file.items[0].kind else {
        panic!("expected function");
    };
    let StmtKind::Let(let_stmt) = &function.body.stmts[0].kind else {
        panic!("expected let");
    };
    let ExprKind::Cast(cast) = &let_stmt.init.as_ref().unwrap().kind else {
        panic!("expected cast");
    };
    assert_eq!(cast.target, None);
    assert!(sources.span_text(cast.target_span).is_some());
}

// ---------------------------------------------------------------------------
// Fixture runner
// ---------------------------------------------------------------------------

#[derive(Debug, Default)]
struct Expectation {
    ok: bool,
    min_errors: usize,
    codes: Vec<String>,
    lines: Vec<u32>,
    min_span: Option<u32>,
}

fn expectation(text: &str) -> Expectation {
    let mut expectation = Expectation::default();
    for line in text.lines() {
        let trimmed = line.trim();
        let Some(rest) = trimmed.strip_prefix("//") else {
            if trimmed.is_empty() {
                continue;
            }
            break;
        };
        let rest = rest.trim();
        if let Some(value) = rest.strip_prefix("expect:") {
            expectation.ok = value.trim() == "ok";
        } else if let Some(value) = rest.strip_prefix("min-errors:") {
            expectation.min_errors = value.trim().parse().unwrap();
        } else if let Some(value) = rest.strip_prefix("codes:") {
            expectation.codes = value
                .split(',')
                .map(|code| code.trim().to_owned())
                .filter(|code| !code.is_empty())
                .collect();
        } else if let Some(value) = rest.strip_prefix("diagnostic-lines:") {
            expectation.lines = value
                .split(',')
                .map(|line| line.trim().parse().unwrap())
                .collect();
        } else if let Some(value) = rest.strip_prefix("min-span:") {
            expectation.min_span = Some(value.trim().parse().unwrap());
        }
    }
    expectation
}

fn fixture_paths() -> Vec<PathBuf> {
    let mut paths = fs::read_dir(workspace_path("tests/cases/parse"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| {
            path.extension()
                .is_some_and(|extension| extension == "lang")
        })
        .collect::<Vec<_>>();
    paths.sort();
    paths
}

#[test]
fn parse_fixtures_have_expected_results_and_spans() {
    let paths = fixture_paths();
    assert!(paths.len() >= 6, "expected at least six parse fixtures");
    for path in paths {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let text = fs::read_to_string(&path).unwrap();
        let expectation = expectation(&text);
        let (sources, _file, output) = parse(&name, &text);

        if expectation.ok {
            assert!(
                output.diagnostics.is_empty(),
                "fixture {name} was expected to parse cleanly:\n{}",
                diagnostics_text(&sources, &output)
            );
            continue;
        }

        assert!(
            !output.diagnostics.is_empty(),
            "fixture {name} was expected to fail"
        );
        assert!(
            output.diagnostics.len() >= expectation.min_errors,
            "fixture {name} had {} diagnostics, expected at least {}:\n{}",
            output.diagnostics.len(),
            expectation.min_errors,
            diagnostics_text(&sources, &output)
        );
        for code in &expectation.codes {
            assert!(
                output
                    .diagnostics
                    .iter()
                    .any(|diagnostic| diagnostic.code.code() == code),
                "fixture {name} did not report {code}:\n{}",
                diagnostics_text(&sources, &output)
            );
        }
        for line in &expectation.lines {
            assert!(
                output.diagnostics.iter().any(|diagnostic| {
                    sources
                        .line_col(diagnostic.primary.file, diagnostic.primary.start)
                        .is_some_and(|location| location.display_line() == *line)
                }),
                "fixture {name} had no diagnostic starting on line {line}:\n{}",
                diagnostics_text(&sources, &output)
            );
        }
        if let Some(min_span) = expectation.min_span {
            assert!(
                output
                    .diagnostics
                    .iter()
                    .any(|diagnostic| diagnostic.primary.len() >= min_span),
                "fixture {name} had no diagnostic with span length >= {min_span}:\n{}",
                diagnostics_text(&sources, &output)
            );
        }
        for diagnostic in &output.diagnostics {
            assert!(!diagnostic.primary.is_synthetic());
            assert!(diagnostic.primary.start <= diagnostic.primary.end);
        }
    }
}

// ---------------------------------------------------------------------------
// AST coverage
// ---------------------------------------------------------------------------

fn all_nodes_source() -> &'static str {
    r#"
struct Wrap<T> {
    value: T;
}

enum Maybe<T> {
    Some(T),
    None,
}

drop<T>(value: &mut Wrap<T>) {}

fn id<T>(x: T) -> T { x }

fn one() -> (i64,) { (1,) }

fn unit_type() -> () { () }

fn callback(f: fn(i64, i64) -> i64, bytes: &[u8]) -> void {
    let _ = f;
    let _ = bytes;
}

fn target() -> never { abort(); }

fn ret() -> i64 requires(true) {
    local_assert(true);
    local_reach();
    proof_reach();
    return 1;
}

fn vac(vacant slot: &mut i64, @x: i64) -> void { }

gen g<T>(value: T, count: usize) -> T {
    yield value;
    yield;
}

fn main() -> void {
    let a: i64 = 1;
    let b = 2;
    let f = 1.5;
    let s = "text";
    let t = true;
    let arr: [i64; 2] = [a, b];
    let tup = (a, b);
    let unit = ();
    let w = Wrap { value: a };
    let v = w.value;
    let idx = arr[0];
    let sl = &arr[0..1];
    let sl2 = &arr[..];
    let p = (a, b);
    let p0 = p.0;
    let cast = -a as f64;
    let call = id(a);
    let generic_call = id::<Array<Array<i64>>>(a);
    let tryv = id::<i64>(a)?;
    proof_assert(a < b);
    let paren = (a);
    let bin = a + b * 2 - b / 2 % 3 << 1 >> 1 & 3 ^ 1 | 2;
    let range = 0..a;
    let cmp1 = a == b;
    let cmp2 = a != b;
    let cmp3 = a < b;
    let cmp4 = a <= b;
    let cmp5 = a > b;
    let cmp6 = a >= b;
    let logic = t && !t || t;
    let neg = -a;
    let pos = +a;
    let not = !t;
    let bnot = ~a;
    let deref = *(&mut a);
    let movev = move w;
    let sh = &a;
    let ex = &mut a;
    let block = { let inner = a; inner };
    let ifv = if (t) { 1 } else if (!t) { 2 } else { 3 };
    let whilev = while (t) { break; };
    let forv = for ((x, y) in (0..a)) {
        continue;
    };
    let matchv = match (Maybe::Some(a)) {
        Maybe::Some(@x) => x,
        Maybe::None => 0,
        0 => 1,
        1.5 => 2,
        -2 => 3,
        true => 4,
        "s" => 5,
        _ => 6,
    };
    let other = Wrap { value: a };
    let Wrap { value: extracted } = move other;
    let other2 = Wrap { value: a };
    let Wrap { value } = move other2;
    let closure = |x: i64| with (factor = a, state = &mut b) {
        *state += x * factor;
        x
    };
    let empty = || 1;
    let pipe_or = |x: bool, y: bool| x || y;
    let @pending: i64;
    pending = a;
    pending += 1;
    drop pending;
    { drop ex; }
    vac(vacant &mut a);
    a;
    return;
}

fn main_tail() -> i64 {
    let x = 1;
    x
}
"#
}

fn invalid_nodes_source() -> &'static str {
    r#"
@
fn bad() -> void {
    let = 1;
    let x = ;
    let bad_type: ;
    @
}
"#
}

#[derive(Default)]
struct Tags(BTreeSet<&'static str>);

impl Tags {
    fn add(&mut self, tag: &'static str) {
        self.0.insert(tag);
    }
}

fn collect_file(file: &File, tags: &mut Tags) {
    for item in &file.items {
        collect_item(item, tags);
    }
}

fn collect_item(item: &Item, tags: &mut Tags) {
    match &item.kind {
        ItemKind::Interface(_) => tags.add("item.interface"),
        ItemKind::InterfaceAlias(_) => tags.add("item.interface_alias"),
        ItemKind::Impl(_) => tags.add("item.impl"),
        ItemKind::Marker(_) => tags.add("item.marker"),
        ItemKind::MarkerImpl(item) => {
            tags.add("item.marker_impl");
            collect_generics(&item.generics, tags);
            collect_type(&item.receiver, tags);
        }
        ItemKind::Struct(item) => {
            tags.add("item.struct");
            collect_generics(&item.generics, tags);
            for field in &item.fields {
                tags.add("field.def");
                collect_type(&field.ty, tags);
            }
        }
        ItemKind::Enum(item) => {
            tags.add("item.enum");
            collect_generics(&item.generics, tags);
            for variant in &item.variants {
                match &variant.payload {
                    VariantPayload::Unit => tags.add("variant.unit"),
                    VariantPayload::Tuple(types) => {
                        tags.add("variant.tuple");
                        for ty in types {
                            collect_type(ty, tags);
                        }
                    }
                }
            }
        }
        ItemKind::Fn(function) | ItemKind::Destructor(function) => {
            tags.add(if matches!(item.kind, ItemKind::Destructor(_)) {
                "item.destructor"
            } else {
                "item.fn"
            });
            collect_generics(&function.generics, tags);
            collect_parameters(&function.params, tags);
            collect_type(&function.result, tags);
            collect_block(&function.body, tags);
        }
        ItemKind::Gen(item) => {
            tags.add("item.gen");
            collect_generics(&item.generics, tags);
            collect_parameters(&item.params, tags);
            collect_type(&item.yielded, tags);
            collect_block(&item.body, tags);
        }
        ItemKind::Invalid => tags.add("item.invalid"),
    }
}

fn collect_generics(generics: &[GenericParam], tags: &mut Tags) {
    if !generics.is_empty() {
        tags.add("generic.param");
    }
}

fn collect_parameters(parameters: &[some_lang::frontend::ast::Parameter], tags: &mut Tags) {
    for parameter in parameters {
        tags.add("parameter");
        if parameter.mutable {
            tags.add("parameter.mutable");
        }
        if parameter.vacant {
            tags.add("parameter.vacant");
        }
        collect_type(&parameter.ty, tags);
    }
}

fn collect_type(ty: &Type, tags: &mut Tags) {
    match &ty.kind {
        TypeKind::Primitive(_) => tags.add("type.primitive"),
        TypeKind::Dyn(_) => tags.add("type.dyn"),
        TypeKind::GeneratorFrame { .. } => panic!("a generator frame has no source type syntax"),
        TypeKind::Path(path) => {
            tags.add("type.path");
            for segment in &path.segments {
                for argument in &segment.args {
                    collect_type(argument, tags);
                }
            }
        }
        TypeKind::Tuple(elements) => {
            tags.add("type.tuple");
            for element in elements {
                collect_type(element, tags);
            }
        }
        TypeKind::InlineArray { element, .. } => {
            tags.add("type.inline_array");
            collect_type(element, tags);
        }
        TypeKind::Slice(element) => {
            tags.add("type.slice");
            collect_type(element, tags);
        }
        TypeKind::Reference { target, .. } => {
            tags.add("type.reference");
            collect_type(target, tags);
        }
        TypeKind::Function { params, result } => {
            tags.add("type.function");
            for param in params {
                collect_type(param, tags);
            }
            collect_type(result, tags);
        }
        TypeKind::Invalid => tags.add("type.invalid"),
    }
}

fn collect_block(block: &Block, tags: &mut Tags) {
    tags.add("block");
    if block.invalid {
        tags.add("block.invalid");
    }
    for stmt in &block.stmts {
        collect_stmt(stmt, tags);
    }
}

fn collect_stmt(stmt: &Stmt, tags: &mut Tags) {
    match &stmt.kind {
        StmtKind::Let(item) => {
            tags.add("stmt.let");
            collect_pattern(&item.pattern, tags);
            if let Some(ty) = &item.ty {
                collect_type(ty, tags);
            }
            if let Some(expr) = &item.init {
                collect_expr(expr, tags);
            }
        }
        StmtKind::Assign(item) => {
            tags.add("stmt.assign");
            if item.op.is_some() {
                tags.add("stmt.assign.compound");
            }
            collect_expr(&item.target, tags);
            collect_expr(&item.value, tags);
        }
        StmtKind::Drop(expr) | StmtKind::Expr { expr, .. } => {
            tags.add(if matches!(stmt.kind, StmtKind::Drop(_)) {
                "stmt.drop"
            } else {
                "stmt.expr"
            });
            if let StmtKind::Expr { semicolon, .. } = &stmt.kind {
                tags.add(if *semicolon {
                    "stmt.expr.semicolon"
                } else {
                    "stmt.expr.tail"
                });
            }
            collect_expr(expr, tags);
        }
        StmtKind::Yield(expr) => {
            if let Some(expr) = expr {
                tags.add("stmt.yield");
                collect_expr(expr, tags);
            } else {
                tags.add("stmt.yield.none");
            }
        }
        StmtKind::Return(expr) => {
            if let Some(expr) = expr {
                tags.add("stmt.return");
                collect_expr(expr, tags);
            } else {
                tags.add("stmt.return.none");
            }
        }
        StmtKind::Break => tags.add("stmt.break"),
        StmtKind::Continue => tags.add("stmt.continue"),
        StmtKind::Block(block) => {
            tags.add("stmt.block");
            collect_block(block, tags);
        }
        StmtKind::Invalid => tags.add("stmt.invalid"),
    }
}

fn collect_expr(expr: &Expr, tags: &mut Tags) {
    match &expr.kind {
        ExprKind::Int(_) => tags.add("expr.int"),
        ExprKind::Float(_) => tags.add("expr.float"),
        ExprKind::String(_) => tags.add("expr.string"),
        ExprKind::Bool(_) => tags.add("expr.bool"),
        ExprKind::Path(_) => tags.add("expr.path"),
        ExprKind::Tuple(elements) => {
            tags.add("expr.tuple");
            for element in elements {
                collect_expr(element, tags);
            }
        }
        ExprKind::Array(elements) => {
            tags.add("expr.array");
            for element in elements {
                collect_expr(element, tags);
            }
        }
        ExprKind::Record(record) => {
            tags.add("expr.record");
            collect_expr(&record.path, tags);
            for field in &record.fields {
                tags.add("record.field");
                collect_expr(&field.value, tags);
            }
        }
        ExprKind::Block(block) => {
            tags.add("expr.block");
            collect_block(block, tags);
        }
        ExprKind::UnsafeBlock(block) => {
            tags.add("expr.unsafe");
            collect_block(block, tags);
        }
        ExprKind::If(if_expr) => {
            tags.add("expr.if");
            collect_if(if_expr, tags);
        }
        ExprKind::Match(match_expr) => {
            tags.add("expr.match");
            collect_expr(&match_expr.operand, tags);
            for arm in &match_expr.arms {
                collect_pattern(&arm.pattern, tags);
                collect_expr(&arm.body, tags);
            }
        }
        ExprKind::While(while_expr) => {
            tags.add("expr.while");
            collect_expr(&while_expr.condition, tags);
            collect_block(&while_expr.body, tags);
        }
        ExprKind::For(for_expr) => {
            tags.add("expr.for");
            collect_pattern(&for_expr.pattern, tags);
            collect_expr(&for_expr.iter, tags);
            collect_block(&for_expr.body, tags);
        }
        ExprKind::Closure(closure) => {
            tags.add("expr.closure");
            for param in &closure.params {
                collect_closure_param(param, tags);
            }
            for capture in &closure.captures {
                collect_capture(capture, tags);
            }
            collect_expr(&closure.body, tags);
        }
        ExprKind::Unary(unary) => {
            tags.add("expr.unary");
            tags.add(unary_tag(unary.op));
            collect_expr(&unary.expr, tags);
        }
        ExprKind::Binary(binary) => {
            tags.add("expr.binary");
            tags.add(binary_tag(binary.op));
            collect_expr(&binary.lhs, tags);
            collect_expr(&binary.rhs, tags);
        }
        ExprKind::Call(call) => {
            tags.add("expr.call");
            collect_expr(&call.callee, tags);
            for argument in &call.args {
                if argument.vacant {
                    tags.add("call.arg.vacant");
                }
                collect_expr(&argument.expr, tags);
            }
        }
        ExprKind::Field(field) => {
            tags.add("expr.field");
            match &field.field {
                FieldName::Named { .. } => tags.add("field.named"),
                FieldName::Index { .. } => tags.add("field.index"),
            }
            collect_expr(&field.base, tags);
        }
        ExprKind::Index(index) => {
            tags.add("expr.index");
            collect_expr(&index.base, tags);
            collect_expr(&index.index, tags);
        }
        ExprKind::Slice(slice) => {
            tags.add("expr.slice");
            collect_expr(&slice.base, tags);
            if let Some(start) = &slice.start {
                collect_expr(start, tags);
            }
            if let Some(end) = &slice.end {
                collect_expr(end, tags);
            }
        }
        ExprKind::Generic(generic) => {
            tags.add("expr.generic");
            collect_expr(&generic.base, tags);
            for argument in &generic.args {
                collect_type(argument, tags);
            }
        }
        ExprKind::Cast(cast) => {
            tags.add("expr.cast");
            collect_expr(&cast.expr, tags);
        }
        ExprKind::Proof(kind, condition) => {
            tags.add(match kind {
                ProofKind::Assert => "expr.proof_assert",
                ProofKind::LocalAssert => "expr.local_assert",
                ProofKind::Reach => "expr.proof_reach",
                ProofKind::LocalReach => "expr.local_reach",
                ProofKind::Requires => "expr.requires",
            });
            if let Some(expr) = condition {
                collect_expr(expr, tags);
            }
        }
        ExprKind::Try(expr) => {
            tags.add("expr.try");
            collect_expr(expr, tags);
        }
        ExprKind::Paren(expr) => {
            tags.add("expr.paren");
            collect_expr(expr, tags);
        }
        ExprKind::Invalid => tags.add("expr.invalid"),
    }
}

fn collect_if(if_expr: &some_lang::frontend::ast::IfExpr, tags: &mut Tags) {
    if matches!(&if_expr.condition.kind, ExprKind::Field(field) if matches!(field.base.kind, ExprKind::Record(_)))
    {
        tags.add("if.condition.record.field");
    }
    collect_expr(&if_expr.condition, tags);
    collect_block(&if_expr.then_branch, tags);
    match &if_expr.else_branch {
        Some(ElseBranch::Block(block)) => {
            tags.add("else.block");
            collect_block(block, tags);
        }
        Some(ElseBranch::If(if_expr)) => {
            tags.add("else.if");
            collect_if(if_expr, tags);
        }
        None => {}
    }
}

fn collect_closure_param(param: &ClosureParam, tags: &mut Tags) {
    tags.add("closure.param");
    if param.mutable {
        tags.add("closure.param.mutable");
    }
    if param.vacant {
        tags.add("closure.param.vacant");
    }
    if let Some(ty) = &param.ty {
        collect_type(ty, tags);
    }
}

fn collect_capture(capture: &Capture, tags: &mut Tags) {
    tags.add("closure.capture");
    if let Some(ty) = &capture.ty {
        collect_type(ty, tags);
    }
    collect_expr(&capture.init, tags);
}

fn collect_pattern(pattern: &Pattern, tags: &mut Tags) {
    match &pattern.kind {
        PatternKind::Wildcard => tags.add("pattern.wildcard"),
        PatternKind::Binding { mutable, .. } => {
            tags.add("pattern.binding");
            if *mutable {
                tags.add("pattern.binding.mutable");
            }
        }
        PatternKind::Literal(literal) => match literal {
            PatternLiteral::Int { .. } => tags.add("pattern.literal.int"),
            PatternLiteral::Float { .. } => tags.add("pattern.literal.float"),
            PatternLiteral::String(_) => tags.add("pattern.literal.string"),
            PatternLiteral::Bool(_) => tags.add("pattern.literal.bool"),
        },
        PatternKind::Tuple(elements) => {
            tags.add("pattern.tuple");
            for element in elements {
                collect_pattern(element, tags);
            }
        }
        PatternKind::Struct { fields, .. } => {
            tags.add("pattern.struct");
            for field in fields {
                tags.add("pattern.field");
                collect_pattern(&field.pattern, tags);
            }
        }
        PatternKind::Variant { payload, .. } => match payload {
            Some(payload) => {
                tags.add("pattern.variant.tuple");
                for element in payload {
                    collect_pattern(element, tags);
                }
            }
            None => tags.add("pattern.variant.unit"),
        },
        PatternKind::Invalid => tags.add("pattern.invalid"),
    }
}

fn unary_tag(op: UnaryOp) -> &'static str {
    match op {
        UnaryOp::Move => "unary.move",
        UnaryOp::Ref => "unary.ref",
        UnaryOp::RefMut => "unary.ref_mut",
        UnaryOp::ReborrowView => panic!("interface elaboration cannot run during parsing"),
        UnaryOp::Deref => "unary.deref",
        UnaryOp::Not => "unary.not",
        UnaryOp::BitNot => "unary.bit_not",
        UnaryOp::Neg => "unary.neg",
        UnaryOp::Pos => "unary.pos",
    }
}

fn binary_tag(op: BinOp) -> &'static str {
    match op {
        BinOp::Mul => "binary.mul",
        BinOp::Div => "binary.div",
        BinOp::Rem => "binary.rem",
        BinOp::Add => "binary.add",
        BinOp::Sub => "binary.sub",
        BinOp::Shl => "binary.shl",
        BinOp::Shr => "binary.shr",
        BinOp::BitAnd => "binary.bit_and",
        BinOp::BitXor => "binary.bit_xor",
        BinOp::BitOr => "binary.bit_or",
        BinOp::Range => "binary.range",
        BinOp::Eq => "binary.eq",
        BinOp::Ne => "binary.ne",
        BinOp::Lt => "binary.lt",
        BinOp::Le => "binary.le",
        BinOp::Gt => "binary.gt",
        BinOp::Ge => "binary.ge",
        BinOp::And => "binary.and",
        BinOp::Or => "binary.or",
    }
}

#[test]
fn every_ast_node_kind_is_exercised() {
    let mut tags = Tags::default();
    let output = assert_clean("all_nodes.lang", all_nodes_source());
    collect_file(&output.file, &mut tags);

    let invalid = parse("invalid_nodes.lang", invalid_nodes_source());
    collect_file(&invalid.2.file, &mut tags);

    let expected = [
        "item.struct",
        "item.enum",
        "item.fn",
        "item.destructor",
        "item.gen",
        "item.invalid",
        "field.def",
        "variant.unit",
        "variant.tuple",
        "generic.param",
        "parameter",
        "parameter.mutable",
        "parameter.vacant",
        "type.primitive",
        "type.path",
        "type.tuple",
        "type.inline_array",
        "type.slice",
        "type.reference",
        "type.function",
        "type.invalid",
        "block",
        "block.invalid",
        "stmt.let",
        "stmt.assign",
        "stmt.assign.compound",
        "stmt.drop",
        "stmt.yield",
        "stmt.yield.none",
        "stmt.return",
        "stmt.return.none",
        "stmt.break",
        "stmt.continue",
        "stmt.expr",
        "stmt.expr.semicolon",
        "stmt.expr.tail",
        "stmt.block",
        "expr.int",
        "expr.float",
        "expr.string",
        "expr.bool",
        "expr.path",
        "expr.tuple",
        "expr.array",
        "expr.record",
        "expr.block",
        "expr.if",
        "expr.match",
        "expr.while",
        "expr.for",
        "expr.closure",
        "expr.unary",
        "expr.binary",
        "expr.call",
        "expr.field",
        "expr.index",
        "expr.slice",
        "expr.generic",
        "expr.cast",
        "expr.proof_assert",
        "expr.proof_reach",
        "expr.local_assert",
        "expr.local_reach",
        "expr.requires",
        "expr.try",
        "expr.paren",
        "expr.invalid",
        "field.named",
        "field.index",
        "record.field",
        "call.arg.vacant",
        "else.block",
        "else.if",
        "closure.param",
        "closure.capture",
        "pattern.wildcard",
        "pattern.binding",
        "pattern.binding.mutable",
        "pattern.literal.int",
        "pattern.literal.float",
        "pattern.literal.string",
        "pattern.literal.bool",
        "pattern.tuple",
        "pattern.struct",
        "pattern.field",
        "pattern.variant.tuple",
        "pattern.variant.unit",
        "pattern.invalid",
        "unary.move",
        "unary.ref",
        "unary.ref_mut",
        "unary.deref",
        "unary.not",
        "unary.bit_not",
        "unary.neg",
        "unary.pos",
        "binary.mul",
        "binary.div",
        "binary.rem",
        "binary.add",
        "binary.sub",
        "binary.shl",
        "binary.shr",
        "binary.bit_and",
        "binary.bit_xor",
        "binary.bit_or",
        "binary.range",
        "binary.eq",
        "binary.ne",
        "binary.lt",
        "binary.le",
        "binary.gt",
        "binary.ge",
        "binary.and",
        "binary.or",
    ];

    let missing = expected
        .iter()
        .filter(|tag| !tags.0.contains(*tag))
        .copied()
        .collect::<Vec<_>>();
    assert!(missing.is_empty(), "missing AST node coverage: {missing:?}");
}
