use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

use crate::diagnostic::{Diagnostic, DiagnosticCode, ResourceLimitCode, TypeCode};
use crate::ids::{
    BodyId, CallableSignatureId, FieldId, GenericParamId, Span, SymbolId, TypeDefId, TypeId,
    TypeVarId, VariantId,
};
use crate::types::definitions::{BuiltinType, Definitions};
use crate::types::interner::{CallableSignature, TypeInterner};
use crate::types::properties;
pub use crate::types::properties::IteratorKind;
use crate::types::{FloatType, IntType, InternalType, ParameterContract, RefMode, TypeKind};

/// How one call argument is passed.
///
/// This mirrors the MIR convention vocabulary so lowering can copy a resolved
/// call shape without a second translation table. The type layer keeps its own
/// definition to avoid depending on MIR representation modules.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ArgumentConvention {
    Value,
    Vacant,
    Reference(RefMode),
    CallableEnvironment,
}

impl ArgumentConvention {
    pub const fn is_vacant(self) -> bool {
        matches!(self, ArgumentConvention::Vacant)
    }

    pub const fn reference_mode(self) -> Option<RefMode> {
        match self {
            ArgumentConvention::Reference(mode) => Some(mode),
            _ => None,
        }
    }
}

impl From<crate::mir::body::ArgumentConvention> for ArgumentConvention {
    fn from(convention: crate::mir::body::ArgumentConvention) -> Self {
        match convention {
            crate::mir::body::ArgumentConvention::Value => ArgumentConvention::Value,
            crate::mir::body::ArgumentConvention::Vacant => ArgumentConvention::Vacant,
            crate::mir::body::ArgumentConvention::Reference(mode) => {
                ArgumentConvention::Reference(mode)
            }
            crate::mir::body::ArgumentConvention::CallableEnvironment => {
                ArgumentConvention::CallableEnvironment
            }
        }
    }
}

/// How lowering intends to read one place.
///
/// `Copy` is an ordinary implicit read and rejects a non-copyable place.
/// `Move` is an explicit source `move`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReadMode {
    Copy,
    Move,
}

impl ReadMode {
    /// Whether finalization must record the copyability decision.
    pub const fn needs_copyability(self) -> bool {
        !matches!(self, ReadMode::Move)
    }
}

/// A local, opaque key for a deferred request.
///
/// Keys are supplied by lowering, so they stay stable across inference runs.
/// The type layer never interprets the raw value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RequestKey(u32);

impl RequestKey {
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    pub const fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    pub const fn index(self) -> usize {
        self.0 as usize
    }

    pub const fn raw(self) -> u32 {
        self.0
    }
}

impl fmt::Display for RequestKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "RequestKey({})", self.0)
    }
}

/// Source-level field name used by a deferred projection request.
pub type FieldSymbol = SymbolId;

/// A type-dependent operation requested while lowering a body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeRequest {
    SelectField {
        key: RequestKey,
        base: TypeTerm,
        field: FieldSymbol,
        result: TypeTerm,
        span: Span,
    },
    ReadPlace {
        key: RequestKey,
        place: TypeTerm,
        result: TypeTerm,
        mode: ReadMode,
        span: Span,
    },
    ArrayLiteral {
        key: RequestKey,
        element: TypeTerm,
        length: usize,
        result: TypeTerm,
        span: Span,
    },
    Iterate {
        key: RequestKey,
        source: TypeTerm,
        item: TypeTerm,
        kind_var: TypeTerm,
        span: Span,
    },
}

impl TypeRequest {
    pub fn key(&self) -> RequestKey {
        match self {
            TypeRequest::SelectField { key, .. }
            | TypeRequest::ReadPlace { key, .. }
            | TypeRequest::ArrayLiteral { key, .. }
            | TypeRequest::Iterate { key, .. } => *key,
        }
    }

    pub fn span(&self) -> Span {
        match self {
            TypeRequest::SelectField { span, .. }
            | TypeRequest::ReadPlace { span, .. }
            | TypeRequest::ArrayLiteral { span, .. }
            | TypeRequest::Iterate { span, .. } => *span,
        }
    }

    fn terms(&self) -> Vec<&TypeTerm> {
        match self {
            TypeRequest::SelectField { base, result, .. } => vec![base, result],
            TypeRequest::ReadPlace { place, result, .. } => vec![place, result],
            TypeRequest::ArrayLiteral {
                element, result, ..
            } => vec![element, result],
            TypeRequest::Iterate {
                source,
                item,
                kind_var,
                ..
            } => vec![source, item, kind_var],
        }
    }
}

/// A request whose operands and result are now concrete.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResolvedRequest {
    SelectField {
        base: TypeId,
        field: FieldId,
        result: TypeId,
        span: Span,
    },
    ReadPlace {
        place: TypeId,
        result: TypeId,
        mode: ReadMode,
        span: Span,
    },
    ArrayLiteral {
        element: TypeId,
        length: usize,
        result: TypeId,
        span: Span,
    },
    Iterate {
        source: TypeId,
        item: TypeId,
        kind: IteratorKind,
        span: Span,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TypeTerm {
    Var(TypeVarId),
    Resolved(TypeId),
    Parameter(GenericParamId),
    Tuple(Vec<TypeTerm>),
    InlineArray {
        element: Box<TypeTerm>,
        length: u64,
    },
    Slice {
        element: Box<TypeTerm>,
    },
    Reference {
        mode: RefMode,
        target: Box<TypeTerm>,
    },
    Nominal {
        definition: TypeDefId,
        arguments: Vec<TypeTerm>,
    },
    Function {
        parameters: Vec<TypeTerm>,
        vacancies: Vec<bool>,
        result: Box<TypeTerm>,
    },
    Closure {
        body: BodyId,
        arguments: Vec<TypeTerm>,
        vacancies: Vec<bool>,
    },
    GeneratorFrame {
        body: BodyId,
        arguments: Vec<TypeTerm>,
    },
    Internal(InternalType),
}

impl TypeTerm {
    pub fn from_type(ty: TypeId, types: &TypeInterner) -> Self {
        let Some(kind) = types.get(ty) else {
            return TypeTerm::Resolved(ty);
        };
        match kind {
            TypeKind::Bool
            | TypeKind::Void
            | TypeKind::Never
            | TypeKind::Integer(_)
            | TypeKind::Float(_) => TypeTerm::Resolved(ty),
            TypeKind::Tuple(elements) => TypeTerm::Tuple(
                elements
                    .iter()
                    .map(|element| Self::from_type(*element, types))
                    .collect(),
            ),
            TypeKind::InlineArray { element, length } => TypeTerm::InlineArray {
                element: Box::new(Self::from_type(*element, types)),
                length: *length,
            },
            TypeKind::Slice { element } => TypeTerm::Slice {
                element: Box::new(Self::from_type(*element, types)),
            },
            TypeKind::Reference { mode, target } => TypeTerm::Reference {
                mode: *mode,
                target: Box::new(Self::from_type(*target, types)),
            },
            TypeKind::Nominal {
                definition,
                arguments,
            } => TypeTerm::Nominal {
                definition: *definition,
                arguments: arguments
                    .iter()
                    .map(|argument| Self::from_type(*argument, types))
                    .collect(),
            },
            TypeKind::Function(signature) => {
                let Some(signature) = types.callable(*signature) else {
                    return TypeTerm::Resolved(ty);
                };
                TypeTerm::Function {
                    parameters: signature
                        .parameters
                        .iter()
                        .map(|parameter| Self::from_type(parameter.passing_type, types))
                        .collect(),
                    vacancies: signature
                        .parameters
                        .iter()
                        .map(|parameter| parameter.permits_vacancy_on_error)
                        .collect(),
                    result: Box::new(Self::from_type(signature.result, types)),
                }
            }
            TypeKind::Closure {
                body,
                arguments,
                vacancies,
            } => TypeTerm::Closure {
                body: *body,
                arguments: arguments
                    .iter()
                    .map(|argument| Self::from_type(*argument, types))
                    .collect(),
                vacancies: vacancies.clone(),
            },
            TypeKind::GeneratorFrame { body, arguments } => TypeTerm::GeneratorFrame {
                body: *body,
                arguments: arguments
                    .iter()
                    .map(|argument| Self::from_type(*argument, types))
                    .collect(),
            },
            TypeKind::Parameter(parameter) => TypeTerm::Parameter(*parameter),
            TypeKind::Internal(internal) => TypeTerm::Internal(*internal),
        }
    }

    pub fn occurs(&self, variable: TypeVarId) -> bool {
        match self {
            TypeTerm::Var(candidate) => *candidate == variable,
            TypeTerm::Resolved(_) | TypeTerm::Parameter(_) | TypeTerm::Internal(_) => false,
            TypeTerm::Tuple(elements) => elements.iter().any(|term| term.occurs(variable)),
            TypeTerm::InlineArray { element, .. } | TypeTerm::Slice { element } => {
                element.occurs(variable)
            }
            TypeTerm::Reference { target, .. } => target.occurs(variable),
            TypeTerm::Nominal { arguments, .. } => {
                arguments.iter().any(|term| term.occurs(variable))
            }
            TypeTerm::Function {
                parameters, result, ..
            } => parameters.iter().any(|term| term.occurs(variable)) || result.occurs(variable),
            TypeTerm::Closure { arguments, .. } | TypeTerm::GeneratorFrame { arguments, .. } => {
                arguments.iter().any(|term| term.occurs(variable))
            }
        }
    }

    pub fn contains_parameter(&self, parameter: GenericParamId) -> bool {
        match self {
            TypeTerm::Parameter(candidate) => *candidate == parameter,
            TypeTerm::Var(_) | TypeTerm::Resolved(_) | TypeTerm::Internal(_) => false,
            TypeTerm::Tuple(elements) => elements
                .iter()
                .any(|term| term.contains_parameter(parameter)),
            TypeTerm::InlineArray { element, .. } | TypeTerm::Slice { element } => {
                element.contains_parameter(parameter)
            }
            TypeTerm::Reference { target, .. } => target.contains_parameter(parameter),
            TypeTerm::Nominal { arguments, .. } => arguments
                .iter()
                .any(|term| term.contains_parameter(parameter)),
            TypeTerm::Function {
                parameters, result, ..
            } => {
                parameters
                    .iter()
                    .any(|term| term.contains_parameter(parameter))
                    || result.contains_parameter(parameter)
            }
            TypeTerm::Closure { arguments, .. } | TypeTerm::GeneratorFrame { arguments, .. } => {
                arguments
                    .iter()
                    .any(|term| term.contains_parameter(parameter))
            }
        }
    }

    pub fn variables(&self) -> Vec<TypeVarId> {
        let mut variables = Vec::new();
        self.collect_variables(&mut variables);
        variables
    }

    fn collect_variables(&self, variables: &mut Vec<TypeVarId>) {
        match self {
            TypeTerm::Var(variable) => variables.push(*variable),
            TypeTerm::Resolved(_) | TypeTerm::Parameter(_) | TypeTerm::Internal(_) => {}
            TypeTerm::Tuple(elements) => {
                for element in elements {
                    element.collect_variables(variables);
                }
            }
            TypeTerm::InlineArray { element, .. } | TypeTerm::Slice { element } => {
                element.collect_variables(variables);
            }
            TypeTerm::Reference { target, .. } => target.collect_variables(variables),
            TypeTerm::Nominal { arguments, .. } => {
                for argument in arguments {
                    argument.collect_variables(variables);
                }
            }
            TypeTerm::Function {
                parameters, result, ..
            } => {
                for parameter in parameters {
                    parameter.collect_variables(variables);
                }
                result.collect_variables(variables);
            }
            TypeTerm::Closure { arguments, .. } | TypeTerm::GeneratorFrame { arguments, .. } => {
                for argument in arguments {
                    argument.collect_variables(variables);
                }
            }
        }
    }
}

fn write_terms(f: &mut fmt::Formatter<'_>, terms: &[TypeTerm]) -> fmt::Result {
    for (index, term) in terms.iter().enumerate() {
        if index > 0 {
            f.write_str(", ")?;
        }
        write!(f, "{term}")?;
    }
    Ok(())
}

impl fmt::Display for TypeTerm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TypeTerm::Var(_) => f.write_str("_"),
            TypeTerm::Resolved(ty) => write!(f, "{ty}"),
            TypeTerm::Parameter(parameter) => write!(f, "{parameter}"),
            TypeTerm::Tuple(elements) => {
                f.write_str("(")?;
                write_terms(f, elements)?;
                if elements.len() == 1 {
                    f.write_str(",")?;
                }
                f.write_str(")")
            }
            TypeTerm::InlineArray { element, length } => write!(f, "[{element}; {length}]"),
            TypeTerm::Slice { element } => write!(f, "[{element}]"),
            TypeTerm::Reference { mode, target } => match mode {
                RefMode::Shared => write!(f, "&{target}"),
                RefMode::Exclusive => write!(f, "&mut {target}"),
            },
            TypeTerm::Nominal {
                definition,
                arguments,
            } => {
                write!(f, "{definition}<")?;
                write_terms(f, arguments)?;
                f.write_str(">")
            }
            TypeTerm::Function {
                parameters, result, ..
            } => {
                f.write_str("fn(")?;
                write_terms(f, parameters)?;
                write!(f, ") -> {result}")
            }
            TypeTerm::Closure { arguments, .. } => {
                f.write_str("closure(")?;
                write_terms(f, arguments)?;
                f.write_str(")")
            }
            TypeTerm::GeneratorFrame { arguments, .. } => {
                if arguments.is_empty() {
                    return f.write_str("generator");
                }
                f.write_str("generator<")?;
                write_terms(f, arguments)?;
                f.write_str(">")
            }
            TypeTerm::Internal(internal) => write!(f, "internal({internal:?})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExpectedSource {
    Annotation,
    Literal,
    Operator,
    Branch,
    CallArgument,
    CallResult,
    Conversion,
    Comparison,
    Contextual,
    Other(String),
}

impl ExpectedSource {
    pub fn as_str(&self) -> &str {
        match self {
            ExpectedSource::Annotation => "annotation",
            ExpectedSource::Literal => "literal",
            ExpectedSource::Operator => "operator",
            ExpectedSource::Branch => "branch",
            ExpectedSource::CallArgument => "call argument",
            ExpectedSource::CallResult => "call result",
            ExpectedSource::Conversion => "conversion",
            ExpectedSource::Comparison => "comparison",
            ExpectedSource::Contextual => "context",
            ExpectedSource::Other(source) => source,
        }
    }
}

impl fmt::Display for ExpectedSource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl From<&str> for ExpectedSource {
    fn from(source: &str) -> Self {
        ExpectedSource::Other(source.to_owned())
    }
}

impl From<String> for ExpectedSource {
    fn from(source: String) -> Self {
        ExpectedSource::Other(source)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VarOrigin {
    Fresh,
    Literal,
    ArrayLiteral,
    Contextual,
    Other(String),
}

impl From<&str> for VarOrigin {
    fn from(origin: &str) -> Self {
        VarOrigin::Other(origin.to_owned())
    }
}

impl From<String> for VarOrigin {
    fn from(origin: String) -> Self {
        VarOrigin::Other(origin)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IntegerLiteralInfo {
    pub magnitude: u128,
    pub negative: bool,
    pub radix: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FloatLiteralInfo {
    pub bits: u64,
}

impl FloatLiteralInfo {
    pub fn from_f64(value: f64) -> Self {
        Self {
            bits: value.to_bits(),
        }
    }

    pub fn value(self) -> f64 {
        f64::from_bits(self.bits)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LiteralInfo {
    pub int: Option<IntegerLiteralInfo>,
    pub float: Option<FloatLiteralInfo>,
    pub span: Span,
}

impl LiteralInfo {
    pub fn integer(magnitude: u128, negative: bool, radix: u32, span: Span) -> Self {
        Self {
            int: Some(IntegerLiteralInfo {
                magnitude,
                negative,
                radix,
            }),
            float: None,
            span,
        }
    }

    pub fn float(value: f64, span: Span) -> Self {
        Self {
            int: None,
            float: Some(FloatLiteralInfo::from_f64(value)),
            span,
        }
    }

    pub fn signed_integer(negative: bool, magnitude: u128, span: Span) -> Self {
        Self::integer(magnitude, negative, 10, span)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NumericTypeKind {
    Integer(IntType),
    Float(FloatType),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NumericType {
    kind: NumericTypeKind,
    type_id: TypeId,
}

impl NumericType {
    pub fn new(kind: NumericTypeKind, type_id: TypeId) -> Self {
        Self { kind, type_id }
    }

    pub fn integer(kind: IntType, type_id: TypeId) -> Self {
        Self::new(NumericTypeKind::Integer(kind), type_id)
    }

    pub fn float(kind: FloatType, type_id: TypeId) -> Self {
        Self::new(NumericTypeKind::Float(kind), type_id)
    }

    pub fn from_type(types: &TypeInterner, ty: TypeId) -> Option<Self> {
        match types.get(ty)? {
            TypeKind::Integer(kind) => Some(Self::integer(*kind, ty)),
            TypeKind::Float(kind) => Some(Self::float(*kind, ty)),
            _ => None,
        }
    }

    pub fn kind(self) -> NumericTypeKind {
        self.kind
    }

    pub fn type_id(self) -> TypeId {
        self.type_id
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NumericAdmission {
    Any,
    SignedOrFloat,
    IntegerOnly,
    AtomicScalar,
    ScalarEquality,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Constraint {
    Equality {
        lhs: TypeTerm,
        rhs: TypeTerm,
        invariant: bool,
        span: Span,
        source: ExpectedSource,
    },
    Numeric {
        term: TypeTerm,
        span: Span,
        admissible: NumericAdmission,
    },
    LiteralFit {
        literal: LiteralInfo,
        term: TypeTerm,
        span: Span,
    },
    ExplicitNumeric {
        term: TypeTerm,
        target: NumericType,
        span: Span,
    },
    DefaultIfUnconstrained {
        var: TypeVarId,
        default: TypeId,
        span: Span,
    },
    SelectField {
        base: TypeTerm,
        field: FieldId,
        result: TypeTerm,
        span: Span,
    },
    FieldByName {
        base: TypeTerm,
        hint: Option<TypeDefId>,
        name: SymbolId,
        result: TypeTerm,
        span: Span,
    },
    VariantProjection {
        base: TypeTerm,
        variant: VariantId,
        index: Option<usize>,
        result: TypeTerm,
        span: Span,
    },
    TupleField {
        base: TypeTerm,
        index: usize,
        result: TypeTerm,
        span: Span,
    },
    ArrayLiteral {
        element: TypeTerm,
        length: usize,
        result: TypeTerm,
        span: Span,
    },
    IndexPlace {
        autoderef: bool,
        container: TypeTerm,
        index: TypeTerm,
        result: TypeTerm,
        span: Span,
    },
    SlicePlace {
        autoderef: bool,
        container: TypeTerm,
        result: TypeTerm,
        span: Span,
    },
    Call {
        callee: TypeTerm,
        arguments: Vec<TypeTerm>,
        result: TypeTerm,
        conventions: Vec<ArgumentConvention>,
        span: Span,
    },
    ClosureExpected {
        closure: TypeTerm,
        expected: TypeTerm,
        span: Span,
    },
    ClosureAnnotation {
        closure: TypeTerm,
        parameters: Vec<TypeTerm>,
        result: Option<TypeTerm>,
        span: Span,
    },
    IteratorSource {
        source: TypeTerm,
        item: TypeTerm,
        span: Span,
    },
    BranchResult {
        arms: Vec<TypeTerm>,
        expected: TypeTerm,
        require_void: bool,
        span: Span,
    },
    RequireVoid {
        term: TypeTerm,
        span: Span,
    },
}

impl Constraint {
    pub fn span(&self) -> Span {
        match self {
            Constraint::Equality { span, .. }
            | Constraint::Numeric { span, .. }
            | Constraint::LiteralFit { span, .. }
            | Constraint::ExplicitNumeric { span, .. }
            | Constraint::DefaultIfUnconstrained { span, .. } => *span,
            Constraint::SelectField { span, .. }
            | Constraint::FieldByName { span, .. }
            | Constraint::VariantProjection { span, .. }
            | Constraint::TupleField { span, .. }
            | Constraint::ArrayLiteral { span, .. }
            | Constraint::IndexPlace { span, .. }
            | Constraint::SlicePlace { span, .. }
            | Constraint::Call { span, .. }
            | Constraint::ClosureExpected { span, .. }
            | Constraint::ClosureAnnotation { span, .. }
            | Constraint::IteratorSource { span, .. }
            | Constraint::BranchResult { span, .. }
            | Constraint::RequireVoid { span, .. } => *span,
        }
    }

    fn variables(&self) -> Vec<TypeVarId> {
        match self {
            Constraint::Equality { lhs, rhs, .. } => {
                let mut variables = lhs.variables();
                variables.extend(rhs.variables());
                variables
            }
            Constraint::Numeric { term, .. }
            | Constraint::LiteralFit { term, .. }
            | Constraint::ExplicitNumeric { term, .. } => term.variables(),
            Constraint::DefaultIfUnconstrained { var, .. } => vec![*var],
            Constraint::SelectField { base, result, .. }
            | Constraint::FieldByName { base, result, .. }
            | Constraint::VariantProjection { base, result, .. }
            | Constraint::TupleField { base, result, .. }
            | Constraint::ArrayLiteral {
                element: base,
                result,
                ..
            }
            | Constraint::IndexPlace {
                container: base,
                index: result,
                ..
            }
            | Constraint::SlicePlace {
                container: base,
                result,
                ..
            }
            | Constraint::IteratorSource {
                source: base,
                item: result,
                ..
            } => {
                let mut variables = base.variables();
                variables.extend(result.variables());
                variables
            }
            Constraint::Call {
                callee,
                arguments,
                result,
                ..
            } => {
                let mut variables = callee.variables();
                for argument in arguments {
                    variables.extend(argument.variables());
                }
                variables.extend(result.variables());
                variables
            }
            Constraint::ClosureExpected {
                closure, expected, ..
            } => {
                let mut variables = closure.variables();
                variables.extend(expected.variables());
                variables
            }
            Constraint::ClosureAnnotation {
                closure,
                parameters,
                result,
                ..
            } => {
                let mut variables = closure.variables();
                for parameter in parameters {
                    variables.extend(parameter.variables());
                }
                if let Some(result) = result {
                    variables.extend(result.variables());
                }
                variables
            }
            Constraint::BranchResult { arms, expected, .. } => {
                let mut variables = expected.variables();
                for arm in arms {
                    variables.extend(arm.variables());
                }
                variables
            }
            Constraint::RequireVoid { term, .. } => term.variables(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IncompleteReason {
    ConstraintLimit,
    IterationLimit,
}

impl fmt::Display for IncompleteReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            IncompleteReason::ConstraintLimit => f.write_str("constraint limit"),
            IncompleteReason::IterationLimit => f.write_str("iteration limit"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InferenceIncomplete {
    pub reason: IncompleteReason,
    pub max_constraints: usize,
    pub max_iterations: usize,
    pub constraints: usize,
    pub iterations: usize,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InferenceError {
    UnusedValue {
        span: Span,
        ty: TypeId,
    },
    Mismatch {
        span: Span,
        expected: ExpectedSource,
        left: TypeTerm,
        right: Box<TypeTerm>,
    },
    Occurs {
        span: Span,
        variable: TypeVarId,
    },
    UnknownTypeDef {
        span: Span,
        definition: TypeDefId,
    },
    ArityMismatch {
        span: Span,
        definition: TypeDefId,
        expected: usize,
        actual: usize,
    },
    CallArityMismatch {
        span: Span,
        expected: usize,
        actual: usize,
    },
    ConventionMismatch {
        span: Span,
        index: usize,
        expected: ArgumentConvention,
        actual: ArgumentConvention,
    },
    UnknownField {
        span: Span,
        definition: TypeDefId,
        field: FieldId,
    },
    UnknownFieldName {
        span: Span,
        definition: TypeDefId,
        name: String,
    },
    UnknownVariant {
        span: Span,
        definition: TypeDefId,
        variant: VariantId,
    },
    VariantPayloadOutOfRange {
        span: Span,
        variant: VariantId,
        index: usize,
        arity: usize,
    },
    NotProjectable {
        span: Span,
        term: TypeTerm,
        operation: &'static str,
    },
    NotCallable {
        span: Span,
        term: TypeTerm,
    },
    NotIndexable {
        span: Span,
        term: TypeTerm,
    },
    NotSliceable {
        span: Span,
        term: TypeTerm,
    },
    ArrayLengthMismatch {
        span: Span,
        expected: u64,
        actual: usize,
    },
    IteratorSourceInvalid {
        span: Span,
        term: TypeTerm,
    },
    GeneratorYieldUnknown {
        span: Span,
        body: BodyId,
    },
    CopyNotAllowed {
        span: Span,
        term: TypeTerm,
        detail: String,
    },
    UnsignedNegation {
        span: Span,
    },
    NotNumeric {
        span: Span,
        term: TypeTerm,
    },
    IntegerRequired {
        span: Span,
        term: TypeTerm,
    },
    InvalidConversion {
        span: Span,
        operand: TypeTerm,
    },
    LiteralOutOfRange {
        span: Span,
        detail: String,
    },
    UnresolvedVariable {
        span: Span,
        variable: TypeVarId,
    },
    MissingTypeInfo {
        span: Span,
        variables: Vec<TypeVarId>,
        related: Vec<Span>,
    },
    Contradiction {
        span: Span,
        detail: String,
    },
    LimitExceeded(InferenceIncomplete),
}

pub type InferError = InferenceError;

impl InferenceError {
    fn mismatch(span: Span, expected: ExpectedSource, left: TypeTerm, right: TypeTerm) -> Self {
        // Keep one term out of line so every inference Result stays compact.
        Self::Mismatch {
            span,
            expected,
            left,
            right: Box::new(right),
        }
    }

    pub fn span(&self) -> Span {
        match self {
            InferenceError::UnusedValue { span, .. }
            | InferenceError::Mismatch { span, .. }
            | InferenceError::Occurs { span, .. }
            | InferenceError::UnknownTypeDef { span, .. }
            | InferenceError::ArityMismatch { span, .. }
            | InferenceError::CallArityMismatch { span, .. }
            | InferenceError::ConventionMismatch { span, .. }
            | InferenceError::UnknownField { span, .. }
            | InferenceError::UnknownFieldName { span, .. }
            | InferenceError::UnknownVariant { span, .. }
            | InferenceError::VariantPayloadOutOfRange { span, .. }
            | InferenceError::NotProjectable { span, .. }
            | InferenceError::NotCallable { span, .. }
            | InferenceError::NotIndexable { span, .. }
            | InferenceError::NotSliceable { span, .. }
            | InferenceError::ArrayLengthMismatch { span, .. }
            | InferenceError::IteratorSourceInvalid { span, .. }
            | InferenceError::GeneratorYieldUnknown { span, .. }
            | InferenceError::CopyNotAllowed { span, .. }
            | InferenceError::UnsignedNegation { span }
            | InferenceError::NotNumeric { span, .. }
            | InferenceError::IntegerRequired { span, .. }
            | InferenceError::InvalidConversion { span, .. }
            | InferenceError::LiteralOutOfRange { span, .. }
            | InferenceError::UnresolvedVariable { span, .. }
            | InferenceError::MissingTypeInfo { span, .. }
            | InferenceError::Contradiction { span, .. } => *span,
            InferenceError::LimitExceeded(incomplete) => incomplete.span,
        }
    }

    pub fn message(&self) -> String {
        match self {
            InferenceError::UnusedValue { ty, .. } => {
                format!("expression statement discards a value of type `{ty}`")
            }
            InferenceError::Mismatch {
                expected,
                left,
                right,
                ..
            } => format!("type mismatch: {left} and {right} (expected from {expected})"),
            InferenceError::Occurs { .. } => {
                "cannot construct an infinite type: _ occurs inside itself".to_owned()
            }
            InferenceError::UnknownTypeDef { definition, .. } => {
                format!("unknown type definition {definition}")
            }
            InferenceError::ArityMismatch {
                definition,
                expected,
                actual,
                ..
            } => format!(
                "type definition {definition} expects {expected} argument(s), found {actual}"
            ),
            InferenceError::CallArityMismatch {
                expected, actual, ..
            } => format!("call expects {expected} argument(s), found {actual}"),
            InferenceError::ConventionMismatch {
                index,
                expected,
                actual,
                ..
            } => format!(
                "argument {index} is passed as {actual:?}, but the callable expects {expected:?}"
            ),
            InferenceError::UnknownField {
                definition, field, ..
            } => format!("type definition {definition} has no field {field}"),
            InferenceError::UnknownFieldName {
                definition, name, ..
            } => format!("type definition {definition} has no field named `{name}`"),
            InferenceError::UnknownVariant {
                definition,
                variant,
                ..
            } => format!("type definition {definition} has no variant {variant}"),
            InferenceError::VariantPayloadOutOfRange {
                variant,
                index,
                arity,
                ..
            } => format!("variant {variant} has {arity} payload field(s), no index {index}"),
            InferenceError::NotProjectable {
                term, operation, ..
            } => format!("cannot apply {operation} projection to {term}"),
            InferenceError::NotCallable { term, .. } => format!("type {term} is not callable"),
            InferenceError::NotIndexable { term, .. } => format!("type {term} cannot be indexed"),
            InferenceError::NotSliceable { term, .. } => {
                format!("type {term} cannot be sliced")
            }
            InferenceError::ArrayLengthMismatch {
                expected, actual, ..
            } => format!("expected inline array length {expected}, found {actual}"),
            InferenceError::IteratorSourceInvalid { term, .. } => {
                format!("type {term} is not a valid iterator source")
            }
            InferenceError::GeneratorYieldUnknown { body, .. } => {
                format!("generator body {body} has no recorded yielded type")
            }
            InferenceError::CopyNotAllowed { term, detail, .. } => {
                format!("type {term} cannot be copied implicitly: {detail}")
            }
            InferenceError::UnsignedNegation { .. } => "cannot negate an unsigned integer".into(),
            InferenceError::NotNumeric { term, .. } => {
                format!("type {term} is not numeric")
            }
            InferenceError::IntegerRequired { term, .. } => {
                format!("operator requires an integer type, found {term}")
            }
            InferenceError::InvalidConversion { operand, .. } => {
                format!("conversion operand {operand} is not numeric")
            }
            InferenceError::LiteralOutOfRange { detail, .. } => detail.clone(),
            InferenceError::UnresolvedVariable { .. } => "cannot infer a type for _".to_owned(),
            InferenceError::MissingTypeInfo { variables, .. } => {
                if variables.is_empty() {
                    return "cannot infer type information".to_owned();
                }
                let names = std::iter::repeat_n("_", variables.len())
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("cannot infer type information for {names}")
            }
            InferenceError::Contradiction { detail, .. } => detail.clone(),
            InferenceError::LimitExceeded(incomplete) => format!(
                "type inference exceeded the {} ({} constraints, {} iterations)",
                incomplete.reason, incomplete.constraints, incomplete.iterations
            ),
        }
    }

    fn type_code(&self) -> TypeCode {
        match self {
            InferenceError::UnknownTypeDef { .. } => TypeCode::UnknownName,
            InferenceError::ArityMismatch { .. } => TypeCode::ArityMismatch,
            InferenceError::InvalidConversion { .. } => TypeCode::InvalidConversion,
            _ => TypeCode::Mismatch,
        }
    }

    pub fn to_diagnostic(&self) -> Diagnostic {
        let code = match self {
            InferenceError::LimitExceeded(_) => {
                DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation)
            }
            _ => DiagnosticCode::Type(self.type_code()),
        };
        let mut diagnostic = Diagnostic::new(code, self.message(), self.span());
        match self {
            InferenceError::UnusedValue { .. } => {
                diagnostic = diagnostic.with_note(
                    "use the value or write `let _ = expression;` to discard it explicitly",
                );
            }
            InferenceError::MissingTypeInfo { related, .. } => {
                for span in related {
                    diagnostic = diagnostic.with_related(*span, "another unresolved use");
                }
            }
            InferenceError::LimitExceeded(incomplete) => {
                diagnostic = diagnostic
                    .with_note(format!("reason: {}", incomplete.reason))
                    .with_note(format!(
                        "constraints: {} of maximum {}",
                        incomplete.constraints, incomplete.max_constraints
                    ))
                    .with_note(format!(
                        "iterations: {} of maximum {}",
                        incomplete.iterations, incomplete.max_iterations
                    ));
            }
            _ => {}
        }
        diagnostic
    }
}

impl fmt::Display for InferenceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message())
    }
}

impl std::error::Error for InferenceError {}

/// Cumulative cost of speculative solves while lowering one body.
/// A body with 1,024 live mutable references can use 34 million units.
pub(crate) const MAX_PROBE_WORK: usize = 40_000_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InferenceLimits {
    pub max_constraints: usize,
    pub max_iterations: usize,
}

impl InferenceLimits {
    pub const fn new(max_constraints: usize, max_iterations: usize) -> Self {
        Self {
            max_constraints,
            max_iterations,
        }
    }
}

impl Default for InferenceLimits {
    fn default() -> Self {
        Self {
            max_constraints: 100_000,
            max_iterations: 10_000,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InferenceResult {
    pub substitution: BTreeMap<TypeVarId, TypeId>,
    pub resolved_count: usize,
    pub diagnostics: Vec<Diagnostic>,
    pub incomplete: Option<InferenceIncomplete>,
    pub errors: Vec<InferenceError>,
    pub resolved_requests: BTreeMap<RequestKey, ResolvedRequest>,
    pub copy_decisions: BTreeMap<RequestKey, bool>,
    pub branch_types: BTreeMap<RequestKey, TypeId>,
}

impl InferenceResult {
    pub fn is_ok(&self) -> bool {
        self.errors.is_empty() && self.incomplete.is_none()
    }

    pub fn into_result(self) -> Result<BTreeMap<TypeVarId, TypeId>, InferenceError> {
        if let Some(error) = self.errors.into_iter().next() {
            return Err(error);
        }
        Ok(self.substitution)
    }
}

#[derive(Debug, Clone)]
struct TypeVarData {
    parent: Option<TypeVarId>,
    binding: Option<TypeTerm>,
    span: Span,
    origin: VarOrigin,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LiteralVarKind {
    Integer,
    Float,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Step {
    Done,
    Deferred,
}

#[derive(Clone)]
pub struct TypeInference<'d> {
    definitions: &'d Definitions,
    invariant_parameters: BTreeSet<GenericParamId>,
    vars: Vec<TypeVarData>,
    pending: VecDeque<Constraint>,
    literal_vars: BTreeMap<TypeVarId, LiteralVarKind>,
    limits: InferenceLimits,
    scheduled: usize,
    remaining_probe_work: usize,
    pub(crate) probe_limit_span: Option<Span>,
    iterations: usize,
    limit_hit: Option<Span>,
    requests: BTreeMap<RequestKey, TypeRequest>,
    copy_requests: BTreeMap<RequestKey, (TypeTerm, Span)>,
    branch_records: Vec<(RequestKey, TypeTerm, Span)>,
    statement_results: Vec<(TypeTerm, Span)>,
    closure_results: BTreeMap<BodyId, TypeTerm>,
    closure_captures: Vec<(BodyId, Vec<TypeTerm>)>,
    bottom_defaults: Vec<(TypeTerm, Span, Vec<TypeVarId>)>,
    yielded_types: BTreeMap<BodyId, TypeTerm>,
    forced_errors: Vec<InferenceError>,
    next_auto_key: u32,
    type_snapshot: BTreeMap<TypeId, TypeKind>,
    callable_snapshot: BTreeMap<CallableSignatureId, CallableSignature>,
}

impl<'d> TypeInference<'d> {
    pub fn new(definitions: &'d Definitions, types: &TypeInterner) -> Self {
        let type_snapshot = (0..types.len())
            .filter_map(|index| {
                let id = TypeId::from_u32(u32::try_from(index).ok()?);
                types.get(id).cloned().map(|kind| (id, kind))
            })
            .collect();
        let callable_snapshot = types
            .callables()
            .iter()
            .map(|(id, signature)| (id, signature.clone()))
            .collect();
        Self {
            definitions,
            invariant_parameters: properties::invariant_parameters(definitions, types),
            vars: Vec::new(),
            pending: VecDeque::new(),
            literal_vars: BTreeMap::new(),
            limits: InferenceLimits::default(),
            scheduled: 0,
            remaining_probe_work: MAX_PROBE_WORK,
            probe_limit_span: None,
            iterations: 0,
            limit_hit: None,
            requests: BTreeMap::new(),
            copy_requests: BTreeMap::new(),
            branch_records: Vec::new(),
            statement_results: Vec::new(),
            closure_results: BTreeMap::new(),
            closure_captures: Vec::new(),
            bottom_defaults: Vec::new(),
            yielded_types: BTreeMap::new(),
            forced_errors: Vec::new(),
            next_auto_key: 0,
            type_snapshot,
            callable_snapshot,
        }
    }

    pub fn with_limits(mut self, limits: InferenceLimits) -> Self {
        self.limits = limits;
        self
    }

    pub fn limits(&self) -> &InferenceLimits {
        &self.limits
    }

    /// Charge the accumulated inference state before asking a speculative
    /// question. The final solve has its own independent constraint budget.
    pub(crate) fn solved_snapshot(&mut self, types: &mut TypeInterner) -> Option<Self> {
        let cost =
            self.scheduled + self.vars.len() + self.requests.len() + self.type_snapshot.len();
        let Some(remaining) = self.remaining_probe_work.checked_sub(cost) else {
            self.probe_limit_span
                .get_or_insert_with(|| self.vars.last().map_or(Span::synthetic(), |v| v.span));
            return None;
        };
        self.remaining_probe_work = remaining;
        let mut snapshot = self.clone();
        let _ = snapshot.solve(types);
        Some(snapshot)
    }

    pub fn fresh_var(&mut self, span: Span, origin: impl Into<VarOrigin>) -> TypeVarId {
        let raw = u32::try_from(self.vars.len()).expect("type variable table exhausted");
        let id = TypeVarId::from_u32(raw);
        self.vars.push(TypeVarData {
            parent: None,
            binding: None,
            span,
            origin: origin.into(),
        });
        id
    }

    pub fn variable_span(&self, variable: TypeVarId) -> Option<Span> {
        self.vars.get(variable.index()).map(|data| data.span)
    }

    pub fn variable_origin(&self, variable: TypeVarId) -> Option<&VarOrigin> {
        self.vars.get(variable.index()).map(|data| &data.origin)
    }

    fn alloc_auto_key(&mut self) -> RequestKey {
        let key = RequestKey::new(self.next_auto_key);
        self.next_auto_key = self.next_auto_key.wrapping_add(1);
        key
    }

    pub(crate) fn is_numeric_or_array_literal(&self, var: TypeVarId) -> bool {
        self.literal_vars.contains_key(&var)
            || matches!(self.variable_origin(var), Some(VarOrigin::ArrayLiteral))
    }

    fn term_shape(&self, term: &TypeTerm, types: &TypeInterner) -> TypeTerm {
        match self.resolve_term(term) {
            TypeTerm::Resolved(ty) => TypeTerm::from_type(ty, types),
            other => other,
        }
    }

    fn snapshot_shape(&self, term: &TypeTerm) -> TypeTerm {
        match self.resolve_term(term) {
            TypeTerm::Resolved(ty) => self.snapshot_term(ty),
            other => other,
        }
    }

    fn snapshot_term(&self, ty: TypeId) -> TypeTerm {
        let Some(kind) = self.type_snapshot.get(&ty).cloned() else {
            return TypeTerm::Resolved(ty);
        };
        match kind {
            TypeKind::Bool
            | TypeKind::Void
            | TypeKind::Never
            | TypeKind::Integer(_)
            | TypeKind::Float(_) => TypeTerm::Resolved(ty),
            TypeKind::Tuple(elements) => TypeTerm::Tuple(
                elements
                    .into_iter()
                    .map(|element| self.snapshot_term(element))
                    .collect(),
            ),
            TypeKind::InlineArray { element, length } => TypeTerm::InlineArray {
                element: Box::new(self.snapshot_term(element)),
                length,
            },
            TypeKind::Slice { element } => TypeTerm::Slice {
                element: Box::new(self.snapshot_term(element)),
            },
            TypeKind::Reference { mode, target } => TypeTerm::Reference {
                mode,
                target: Box::new(self.snapshot_term(target)),
            },
            TypeKind::Nominal {
                definition,
                arguments,
            } => TypeTerm::Nominal {
                definition,
                arguments: arguments
                    .into_iter()
                    .map(|argument| self.snapshot_term(argument))
                    .collect(),
            },
            TypeKind::Function(signature) => {
                let Some(signature) = self.callable_snapshot.get(&signature) else {
                    return TypeTerm::Resolved(ty);
                };
                TypeTerm::Function {
                    parameters: signature
                        .parameters
                        .iter()
                        .map(|parameter| self.snapshot_term(parameter.passing_type))
                        .collect(),
                    vacancies: signature
                        .parameters
                        .iter()
                        .map(|parameter| parameter.permits_vacancy_on_error)
                        .collect(),
                    result: Box::new(self.snapshot_term(signature.result)),
                }
            }
            TypeKind::Closure {
                body,
                arguments,
                vacancies,
            } => TypeTerm::Closure {
                body,
                arguments: arguments
                    .into_iter()
                    .map(|argument| self.snapshot_term(argument))
                    .collect(),
                vacancies,
            },
            TypeKind::GeneratorFrame { body, arguments } => TypeTerm::GeneratorFrame {
                body,
                arguments: arguments
                    .into_iter()
                    .map(|argument| self.snapshot_term(argument))
                    .collect(),
            },
            TypeKind::Parameter(parameter) => TypeTerm::Parameter(parameter),
            TypeKind::Internal(internal) => TypeTerm::Internal(internal),
        }
    }

    fn term_span(&self, terms: &[&TypeTerm]) -> Span {
        terms
            .iter()
            .flat_map(|term| term.variables())
            .find_map(|variable| self.variable_span(variable))
            .unwrap_or_else(Span::synthetic)
    }

    fn definition_substitution(
        &self,
        definition: TypeDefId,
        arguments: &[TypeTerm],
        span: Span,
    ) -> Result<BTreeMap<GenericParamId, TypeTerm>, InferenceError> {
        let def = self
            .definitions
            .type_def(definition)
            .ok_or(InferenceError::UnknownTypeDef { span, definition })?;
        if def.generics.len() != arguments.len() {
            return Err(InferenceError::ArityMismatch {
                span,
                definition,
                expected: def.generics.len(),
                actual: arguments.len(),
            });
        }
        Ok(def
            .generics
            .iter()
            .zip(arguments.iter())
            .map(|(generic, argument)| (generic.id, argument.clone()))
            .collect())
    }

    pub(crate) fn projected_field_term(
        &self,
        base: &TypeTerm,
        field: FieldId,
        span: Span,
        types: &TypeInterner,
    ) -> Result<(TypeDefId, TypeTerm), InferenceError> {
        let TypeTerm::Nominal {
            definition,
            arguments,
        } = base
        else {
            return Err(InferenceError::NotProjectable {
                span,
                term: base.clone(),
                operation: "field",
            });
        };
        let def = self
            .definitions
            .type_def(*definition)
            .ok_or(InferenceError::UnknownTypeDef {
                span,
                definition: *definition,
            })?;
        let field_def = def.field(field).ok_or(InferenceError::UnknownField {
            span,
            definition: *definition,
            field,
        })?;
        if !field_def.visible_at(span) {
            return Err(InferenceError::UnknownFieldName {
                span,
                definition: *definition,
                name: self
                    .definitions
                    .symbol_name(field_def.name)
                    .unwrap_or("<unknown>")
                    .to_owned(),
            });
        }
        let substitution = self.definition_substitution(*definition, arguments, span)?;
        let ty = TypeTerm::from_type(field_def.ty, types);
        Ok((*definition, substitute_parameters(&ty, &substitution)))
    }

    fn projected_field_by_name_term(
        &self,
        base: &TypeTerm,
        name: SymbolId,
        span: Span,
        types: &TypeInterner,
    ) -> Result<(TypeDefId, FieldId, TypeTerm), InferenceError> {
        let TypeTerm::Nominal {
            definition,
            arguments,
        } = base
        else {
            return Err(InferenceError::NotProjectable {
                span,
                term: base.clone(),
                operation: "field",
            });
        };
        let def = self
            .definitions
            .type_def(*definition)
            .ok_or(InferenceError::UnknownTypeDef {
                span,
                definition: *definition,
            })?;
        let field_def = def
            .field_by_symbol(name)
            .filter(|field| field.visible_at(span))
            .ok_or_else(|| InferenceError::UnknownFieldName {
                span,
                definition: *definition,
                name: self
                    .definitions
                    .symbol_name(name)
                    .unwrap_or("<unknown>")
                    .to_owned(),
            })?;
        let substitution = self.definition_substitution(*definition, arguments, span)?;
        let ty = TypeTerm::from_type(field_def.ty, types);
        Ok((
            *definition,
            field_def.id,
            substitute_parameters(&ty, &substitution),
        ))
    }

    fn projected_variant_term(
        &self,
        base: &TypeTerm,
        variant: VariantId,
        index: Option<usize>,
        span: Span,
        types: &mut TypeInterner,
    ) -> Result<TypeTerm, InferenceError> {
        let TypeTerm::Nominal {
            definition,
            arguments,
        } = base
        else {
            return Err(InferenceError::NotProjectable {
                span,
                term: base.clone(),
                operation: "variant",
            });
        };
        let def = self
            .definitions
            .type_def(*definition)
            .ok_or(InferenceError::UnknownTypeDef {
                span,
                definition: *definition,
            })?;
        let variant_def = def.variant(variant).ok_or(InferenceError::UnknownVariant {
            span,
            definition: *definition,
            variant,
        })?;
        let substitution = self.definition_substitution(*definition, arguments, span)?;
        let payload = variant_def
            .payload
            .iter()
            .map(|ty| substitute_parameters(&TypeTerm::from_type(*ty, types), &substitution))
            .collect::<Vec<_>>();
        match index {
            Some(index) => {
                payload
                    .get(index)
                    .cloned()
                    .ok_or(InferenceError::VariantPayloadOutOfRange {
                        span,
                        variant,
                        index,
                        arity: payload.len(),
                    })
            }
            None if payload.is_empty() => Ok(TypeTerm::Resolved(types.void())),
            None => Ok(TypeTerm::Tuple(payload)),
        }
    }

    fn root(&self, variable: TypeVarId) -> TypeVarId {
        let mut root = variable;
        while let Some(parent) = self.vars[root.index()].parent {
            root = parent;
        }
        root
    }

    pub fn find(&mut self, variable: TypeVarId) -> TypeVarId {
        let root = self.root(variable);
        let mut current = variable;
        while current != root {
            let parent = self.vars[current.index()]
                .parent
                .expect("non-root type variable must have a parent");
            self.vars[current.index()].parent = Some(root);
            current = parent;
        }
        root
    }

    pub fn resolve_term(&self, term: &TypeTerm) -> TypeTerm {
        match term {
            TypeTerm::Var(variable) => {
                let root = self.root(*variable);
                match &self.vars[root.index()].binding {
                    Some(binding) => binding.clone(),
                    None => TypeTerm::Var(root),
                }
            }
            other => other.clone(),
        }
    }

    fn is_never_term(&self, term: &TypeTerm) -> bool {
        match term {
            TypeTerm::Resolved(id) => matches!(self.type_snapshot.get(id), Some(TypeKind::Never)),
            _ => false,
        }
    }

    pub fn occurs(&self, variable: TypeVarId, term: &TypeTerm) -> bool {
        let root = self.root(variable);
        self.occurs_root(root, term, &mut BTreeSet::new())
    }

    fn occurs_root(
        &self,
        root: TypeVarId,
        term: &TypeTerm,
        expanded: &mut BTreeSet<TypeVarId>,
    ) -> bool {
        match term {
            TypeTerm::Var(candidate) => {
                let candidate = self.root(*candidate);
                if candidate == root {
                    return true;
                }
                // A variable may already be bound to a term that mentions the
                // variable being bound. Follow bindings, not just roots, so
                // nested cycles are caught before they reach materialization.
                if !expanded.insert(candidate) {
                    return false;
                }
                match &self.vars[candidate.index()].binding {
                    Some(binding) => self.occurs_root(root, binding, expanded),
                    None => false,
                }
            }
            TypeTerm::Resolved(_) | TypeTerm::Parameter(_) | TypeTerm::Internal(_) => false,
            TypeTerm::Tuple(elements) => elements
                .iter()
                .any(|term| self.occurs_root(root, term, expanded)),
            TypeTerm::InlineArray { element, .. } | TypeTerm::Slice { element } => {
                self.occurs_root(root, element, expanded)
            }
            TypeTerm::Reference { target, .. } => self.occurs_root(root, target, expanded),
            TypeTerm::Nominal { arguments, .. } => arguments
                .iter()
                .any(|term| self.occurs_root(root, term, expanded)),
            TypeTerm::Function {
                parameters, result, ..
            } => {
                parameters
                    .iter()
                    .any(|term| self.occurs_root(root, term, expanded))
                    || self.occurs_root(root, result, expanded)
            }
            TypeTerm::Closure { arguments, .. } | TypeTerm::GeneratorFrame { arguments, .. } => {
                arguments
                    .iter()
                    .any(|term| self.occurs_root(root, term, expanded))
            }
        }
    }

    fn bind_var(
        &mut self,
        variable: TypeVarId,
        term: TypeTerm,
        span: Span,
        _source: ExpectedSource,
    ) -> Result<(), InferenceError> {
        let root = self.find(variable);
        let term = self.resolve_term(&term);
        match term {
            TypeTerm::Var(other) => {
                let other = self.find(other);
                if root == other {
                    return Ok(());
                }
                let (parent, child) = if root.index() <= other.index() {
                    (root, other)
                } else {
                    (other, root)
                };
                self.vars[child.index()].parent = Some(parent);
                Ok(())
            }
            term => {
                if self.occurs(root, &term) {
                    return Err(InferenceError::Occurs {
                        span,
                        variable: root,
                    });
                }
                self.vars[root.index()].binding = Some(term);
                Ok(())
            }
        }
    }

    fn union_vars(&mut self, left: TypeVarId, right: TypeVarId) -> TypeVarId {
        let left = self.find(left);
        let right = self.find(right);
        if left == right {
            return left;
        }
        let (parent, child) = if left.index() <= right.index() {
            (left, right)
        } else {
            (right, left)
        };
        self.vars[child.index()].parent = Some(parent);
        parent
    }

    pub fn unify(
        &mut self,
        lhs: TypeTerm,
        rhs: TypeTerm,
        span: Span,
        source: ExpectedSource,
    ) -> Result<(), InferenceError> {
        let lhs = self.resolve_term(&lhs);
        let rhs = self.resolve_term(&rhs);
        // The left term is the actual value and the right term is the
        // expected value. Bottom may satisfy any expectation, but a concrete
        // actual value cannot satisfy an expected `never`.
        if self.is_never_term(&lhs) && !self.is_never_term(&rhs) && !matches!(rhs, TypeTerm::Var(_))
        {
            return Ok(());
        }
        if self.is_never_term(&rhs) && !self.is_never_term(&lhs) && !matches!(lhs, TypeTerm::Var(_))
        {
            return Err(InferenceError::mismatch(span, source, lhs, rhs));
        }
        match (lhs, rhs) {
            (TypeTerm::Var(left), TypeTerm::Var(right)) => {
                self.union_vars(left, right);
                Ok(())
            }
            (TypeTerm::Var(left), right) => self.bind_var(left, right, span, source),
            (
                TypeTerm::Function {
                    parameters,
                    vacancies,
                    result,
                },
                TypeTerm::Var(expected),
            ) if self.is_never_term(&result) => {
                // A callable result is covariant. Keep its upper bound open
                // until other values at this sink have supplied their results.
                let result = TypeTerm::Var(self.fresh_var(span, "callable result"));
                self.bottom_default(result.clone(), span, Vec::new());
                self.bind_var(
                    expected,
                    TypeTerm::Function {
                        parameters,
                        vacancies,
                        result: Box::new(result),
                    },
                    span,
                    source,
                )
            }
            (left, TypeTerm::Var(right)) => self.bind_var(right, left, span, source),
            (TypeTerm::Resolved(left), TypeTerm::Resolved(right)) => {
                if left == right {
                    Ok(())
                } else {
                    Err(InferenceError::mismatch(
                        span,
                        source,
                        TypeTerm::Resolved(left),
                        TypeTerm::Resolved(right),
                    ))
                }
            }
            (TypeTerm::Parameter(left), TypeTerm::Parameter(right)) => {
                if left == right {
                    Ok(())
                } else {
                    Err(InferenceError::mismatch(
                        span,
                        source,
                        TypeTerm::Parameter(left),
                        TypeTerm::Parameter(right),
                    ))
                }
            }
            (TypeTerm::Internal(left), TypeTerm::Internal(right)) => {
                if left == right {
                    Ok(())
                } else {
                    Err(InferenceError::mismatch(
                        span,
                        source,
                        TypeTerm::Internal(left),
                        TypeTerm::Internal(right),
                    ))
                }
            }
            (TypeTerm::Tuple(left), TypeTerm::Tuple(right)) => {
                self.unify_same_arity(left, right, span, source)
            }
            (
                TypeTerm::InlineArray {
                    element: left,
                    length: left_length,
                },
                TypeTerm::InlineArray {
                    element: right,
                    length: right_length,
                },
            ) => {
                if left_length != right_length {
                    return Err(InferenceError::mismatch(
                        span,
                        source,
                        TypeTerm::InlineArray {
                            element: left,
                            length: left_length,
                        },
                        TypeTerm::InlineArray {
                            element: right,
                            length: right_length,
                        },
                    ));
                }
                self.unify(*left, *right, span, source)
            }
            (TypeTerm::Slice { element: left }, TypeTerm::Slice { element: right }) => {
                self.unify(*left, *right, span, source)
            }
            (
                TypeTerm::Reference {
                    mode: left_mode,
                    target: left_target,
                },
                TypeTerm::Reference {
                    mode: right_mode,
                    target: right_target,
                },
            ) => {
                if left_mode != right_mode {
                    return Err(InferenceError::mismatch(
                        span,
                        source,
                        TypeTerm::Reference {
                            mode: left_mode,
                            target: left_target,
                        },
                        TypeTerm::Reference {
                            mode: right_mode,
                            target: right_target,
                        },
                    ));
                }
                if left_mode == RefMode::Exclusive {
                    self.unify_invariant(*left_target, *right_target, span, source)
                } else {
                    self.unify(*left_target, *right_target, span, source)
                }
            }
            (
                TypeTerm::Nominal {
                    definition: left_definition,
                    arguments: left_arguments,
                },
                TypeTerm::Nominal {
                    definition: right_definition,
                    arguments: right_arguments,
                },
            ) => {
                if left_definition != right_definition {
                    return Err(InferenceError::mismatch(
                        span,
                        source,
                        TypeTerm::Nominal {
                            definition: left_definition,
                            arguments: left_arguments,
                        },
                        TypeTerm::Nominal {
                            definition: right_definition,
                            arguments: right_arguments,
                        },
                    ));
                }
                let expected = self.definitions.generic_arity(left_definition).ok_or(
                    InferenceError::UnknownTypeDef {
                        span,
                        definition: left_definition,
                    },
                )?;
                if left_arguments.len() != right_arguments.len() || expected != left_arguments.len()
                {
                    return Err(InferenceError::ArityMismatch {
                        span,
                        definition: left_definition,
                        expected,
                        actual: right_arguments.len(),
                    });
                }
                for (index, (left, right)) in
                    left_arguments.into_iter().zip(right_arguments).enumerate()
                {
                    let parameter = self
                        .definitions
                        .type_def(left_definition)
                        .expect("checked definition")
                        .generics[index]
                        .id;
                    if self.invariant_parameters.contains(&parameter) {
                        self.unify_invariant(left, right, span, source.clone())?;
                    } else {
                        self.unify(left, right, span, source.clone())?;
                    }
                }
                Ok(())
            }
            (
                TypeTerm::Function {
                    parameters: left_parameters,
                    vacancies: left_vacancies,
                    result: left_result,
                },
                TypeTerm::Function {
                    parameters: right_parameters,
                    vacancies: right_vacancies,
                    result: right_result,
                },
            ) => {
                self.unify_vacancies(&left_vacancies, &right_vacancies, span)?;
                self.unify_function_parameters(
                    left_parameters,
                    right_parameters,
                    span,
                    source.clone(),
                )?;
                self.unify_covariant_result(*left_result, *right_result, span, source)
            }
            (
                TypeTerm::Closure {
                    body: left_body,
                    arguments: left_arguments,
                    vacancies: left_vacancies,
                },
                TypeTerm::Closure {
                    body: right_body,
                    arguments: right_arguments,
                    vacancies: right_vacancies,
                },
            ) => {
                if left_body != right_body {
                    return Err(InferenceError::mismatch(
                        span,
                        source,
                        TypeTerm::Closure {
                            body: left_body,
                            arguments: left_arguments,
                            vacancies: left_vacancies,
                        },
                        TypeTerm::Closure {
                            body: right_body,
                            arguments: right_arguments,
                            vacancies: right_vacancies,
                        },
                    ));
                }
                self.unify_vacancies(&left_vacancies, &right_vacancies, span)?;
                self.unify_function_parameters(left_arguments, right_arguments, span, source)
            }
            (
                TypeTerm::Closure {
                    body,
                    arguments: closure_parameters,
                    vacancies: closure_vacancies,
                },
                TypeTerm::Function {
                    parameters,
                    vacancies,
                    result,
                },
            ) => {
                // A closure value may be used where a callable shape is
                // expected. The runtime value still carries its body; only the
                // static shape is compared here.
                self.unify_vacancies(&closure_vacancies, &vacancies, span)?;
                self.unify_function_parameters(
                    closure_parameters,
                    parameters,
                    span,
                    source.clone(),
                )?;
                self.closure_result_covariant(body, *result, span, source)
            }
            (
                TypeTerm::Function {
                    parameters,
                    vacancies,
                    result,
                },
                TypeTerm::Closure {
                    body,
                    arguments: closure_parameters,
                    vacancies: closure_vacancies,
                },
            ) => {
                // The expected callable shape is on the left and the actual
                // closure is on the right. Parameter types remain
                // contravariant; the closure result is an actual value result.
                self.unify_vacancies(&closure_vacancies, &vacancies, span)?;
                self.unify_function_parameters(
                    closure_parameters,
                    parameters,
                    span,
                    source.clone(),
                )?;
                self.closure_result_covariant(body, *result, span, source)
            }
            (
                TypeTerm::GeneratorFrame {
                    body: left_body,
                    arguments: left_arguments,
                },
                TypeTerm::GeneratorFrame {
                    body: right_body,
                    arguments: right_arguments,
                },
            ) => {
                if left_body != right_body {
                    return Err(InferenceError::mismatch(
                        span,
                        source,
                        TypeTerm::GeneratorFrame {
                            body: left_body,
                            arguments: left_arguments,
                        },
                        TypeTerm::GeneratorFrame {
                            body: right_body,
                            arguments: right_arguments,
                        },
                    ));
                }
                self.unify_same_arity(left_arguments, right_arguments, span, source)
            }
            (left, right) => Err(InferenceError::mismatch(span, source, left, right)),
        }
    }

    fn unify_same_arity(
        &mut self,
        left: Vec<TypeTerm>,
        right: Vec<TypeTerm>,
        span: Span,
        source: ExpectedSource,
    ) -> Result<(), InferenceError> {
        if left.len() != right.len() {
            return Err(InferenceError::mismatch(
                span,
                source,
                TypeTerm::Tuple(left),
                TypeTerm::Tuple(right),
            ));
        }
        for (left, right) in left.into_iter().zip(right) {
            self.unify(left, right, span, source.clone())?;
        }
        Ok(())
    }

    /// Compare function parameter lists contravariantly.
    ///
    /// `actual` is the parameter list of the value being used; `expected` is
    /// the parameter list of the callable shape required by the context. A
    /// caller may pass any `expected` value to the actual callable, so the
    /// expected parameter type must be a subtype of the actual parameter type.
    /// In particular an actual `never` parameter cannot accept a non-`never`
    /// caller argument, while an expected `never` parameter is safe for any
    /// actual parameter.
    fn unify_vacancies(
        &self,
        actual: &[bool],
        expected: &[bool],
        span: Span,
    ) -> Result<(), InferenceError> {
        if actual.len() != expected.len() {
            return Ok(());
        }
        for (index, (actual, expected)) in actual.iter().zip(expected.iter()).enumerate() {
            if actual != expected {
                return Err(InferenceError::Contradiction {
                    span,
                    detail: format!("vacancy contract mismatch for parameter {index}"),
                });
            }
        }
        Ok(())
    }

    fn unify_function_parameters(
        &mut self,
        actual: Vec<TypeTerm>,
        expected: Vec<TypeTerm>,
        span: Span,
        source: ExpectedSource,
    ) -> Result<(), InferenceError> {
        if actual.len() != expected.len() {
            return Err(InferenceError::mismatch(
                span,
                source,
                TypeTerm::Tuple(actual),
                TypeTerm::Tuple(expected),
            ));
        }
        for (actual, expected) in actual.into_iter().zip(expected) {
            self.unify_parameter_term(actual, expected, span, source.clone())?;
        }
        Ok(())
    }

    /// Check one parameter position contravariantly.
    ///
    /// The callable being used has parameter type `actual`; its context expects
    /// `expected`. Since callers may pass an `expected` value into the actual
    /// callable, `expected` must be a subtype of `actual`. `never` is the
    /// bottom type, so this relation must be applied recursively through tuple,
    /// array, reference, nominal, and callable parameter structure rather than
    /// only at the outer edge.
    fn unify_parameter_term(
        &mut self,
        actual: TypeTerm,
        expected: TypeTerm,
        span: Span,
        source: ExpectedSource,
    ) -> Result<(), InferenceError> {
        let actual = self.resolve_term(&actual);
        let expected = self.resolve_term(&expected);
        if actual == expected {
            return Ok(());
        }
        if matches!(actual, TypeTerm::Var(_)) || matches!(expected, TypeTerm::Var(_)) {
            return self.unify(actual, expected, span, source);
        }
        if self.is_never_term(&expected) {
            // `never` is a subtype of every parameter type.
            return Ok(());
        }
        if self.is_never_term(&actual) {
            // Only another `never` may satisfy an actual `never` parameter.
            return Err(InferenceError::mismatch(span, source, actual, expected));
        }
        match (actual, expected) {
            (TypeTerm::Tuple(actual_elements), TypeTerm::Tuple(expected_elements)) => {
                if actual_elements.len() != expected_elements.len() {
                    return Err(InferenceError::mismatch(
                        span,
                        source,
                        TypeTerm::Tuple(actual_elements),
                        TypeTerm::Tuple(expected_elements),
                    ));
                }
                for (actual, expected) in actual_elements.into_iter().zip(expected_elements) {
                    self.unify_parameter_term(actual, expected, span, source.clone())?;
                }
                Ok(())
            }
            (
                TypeTerm::InlineArray {
                    element: actual_element,
                    length: actual_length,
                },
                TypeTerm::InlineArray {
                    element: expected_element,
                    length: expected_length,
                },
            ) if actual_length == expected_length => {
                self.unify_parameter_term(*actual_element, *expected_element, span, source)
            }
            (TypeTerm::Slice { element: actual }, TypeTerm::Slice { element: expected }) => {
                self.unify_parameter_term(*actual, *expected, span, source)
            }
            (
                TypeTerm::Reference {
                    mode: actual_mode,
                    target: actual_target,
                },
                TypeTerm::Reference {
                    mode: expected_mode,
                    target: expected_target,
                },
            ) if actual_mode == expected_mode => {
                if actual_mode == RefMode::Exclusive {
                    self.unify_invariant(*actual_target, *expected_target, span, source)
                } else {
                    self.unify_parameter_term(*actual_target, *expected_target, span, source)
                }
            }
            (
                TypeTerm::Nominal {
                    definition: actual_definition,
                    arguments: actual_arguments,
                },
                TypeTerm::Nominal {
                    definition: expected_definition,
                    arguments: expected_arguments,
                },
            ) if actual_definition == expected_definition
                && actual_arguments.len() == expected_arguments.len() =>
            {
                for (index, (actual, expected)) in actual_arguments
                    .into_iter()
                    .zip(expected_arguments)
                    .enumerate()
                {
                    if self
                        .definitions
                        .type_def(actual_definition)
                        .and_then(|d| d.generics.get(index))
                        .is_some_and(|p| self.invariant_parameters.contains(&p.id))
                    {
                        self.unify_invariant(actual, expected, span, source.clone())?;
                    } else {
                        self.unify_parameter_term(actual, expected, span, source.clone())?;
                    }
                }
                Ok(())
            }
            (
                TypeTerm::Function {
                    parameters: actual_parameters,
                    vacancies: actual_vacancies,
                    result: actual_result,
                },
                TypeTerm::Function {
                    parameters: expected_parameters,
                    vacancies: expected_vacancies,
                    result: expected_result,
                },
            ) => {
                // Function parameters are contravariant again, while results
                // stay covariant.
                self.unify_vacancies(&actual_vacancies, &expected_vacancies, span)?;
                self.unify_function_parameters(
                    expected_parameters,
                    actual_parameters,
                    span,
                    source.clone(),
                )?;
                self.unify_covariant_result(*expected_result, *actual_result, span, source)
            }
            (actual, expected) => self.unify(actual, expected, span, source),
        }
    }

    /// Writable storage permits both reading and writing its element type.
    fn unify_invariant(
        &mut self,
        actual: TypeTerm,
        expected: TypeTerm,
        span: Span,
        source: ExpectedSource,
    ) -> Result<(), InferenceError> {
        self.unify_parameter_term(actual.clone(), expected.clone(), span, source.clone())?;
        self.unify_parameter_term(expected, actual, span, source)
    }

    /// Compare callable results covariantly. An actual `never` result may
    /// satisfy any expected result, but a real result cannot satisfy an
    /// expected `never`.
    fn unify_covariant_result(
        &mut self,
        actual: TypeTerm,
        expected: TypeTerm,
        span: Span,
        source: ExpectedSource,
    ) -> Result<(), InferenceError> {
        let actual = self.resolve_term(&actual);
        let expected = self.resolve_term(&expected);
        if self.is_never_term(&actual) && matches!(expected, TypeTerm::Var(_)) {
            self.bottom_default(expected, span, Vec::new());
            return Ok(());
        }
        self.unify(actual, expected, span, source)
    }

    fn closure_result_covariant(
        &mut self,
        body: BodyId,
        expected: TypeTerm,
        span: Span,
        source: ExpectedSource,
    ) -> Result<(), InferenceError> {
        if let Some(existing) = self.closure_results.get(&body).cloned() {
            self.unify_covariant_result(existing, expected, span, source)
        } else {
            self.closure_results.insert(body, expected);
            Ok(())
        }
    }

    fn schedule(&mut self, constraint: Constraint) {
        self.scheduled += 1;
        if self.scheduled > self.limits.max_constraints {
            if self.limit_hit.is_none() {
                self.limit_hit = Some(constraint.span());
            }
            return;
        }
        self.pending.push_back(constraint);
    }

    pub fn equalize(&mut self, lhs: TypeTerm, rhs: TypeTerm, span: Span, source: ExpectedSource) {
        self.schedule(Constraint::Equality {
            lhs,
            rhs,
            invariant: false,
            span,
            source,
        });
    }

    pub fn require_same_type(
        &mut self,
        lhs: TypeTerm,
        rhs: TypeTerm,
        span: Span,
        source: ExpectedSource,
    ) {
        self.schedule(Constraint::Equality {
            lhs,
            rhs,
            invariant: true,
            span,
            source,
        });
    }

    pub fn require_numeric(&mut self, term: TypeTerm, span: Span) {
        self.schedule(Constraint::Numeric {
            term,
            span,
            admissible: NumericAdmission::Any,
        });
    }

    pub fn require_negatable(&mut self, term: TypeTerm, span: Span) {
        self.schedule(Constraint::Numeric {
            term,
            span,
            admissible: NumericAdmission::SignedOrFloat,
        });
    }

    pub fn require_scalar_equality(&mut self, term: TypeTerm, span: Span) {
        self.schedule(Constraint::Numeric {
            term,
            span,
            admissible: NumericAdmission::ScalarEquality,
        });
    }

    pub fn integer_only(&mut self, term: TypeTerm, span: Span) {
        self.schedule(Constraint::Numeric {
            term,
            span,
            admissible: NumericAdmission::IntegerOnly,
        });
    }

    pub fn atomic_scalar(&mut self, term: TypeTerm, span: Span) {
        self.schedule(Constraint::Numeric {
            term,
            span,
            admissible: NumericAdmission::AtomicScalar,
        });
    }

    pub fn literal(&mut self, value: LiteralInfo, term: TypeTerm, span: Span) {
        let kind = match (value.int.is_some(), value.float.is_some()) {
            (true, false) => Some(LiteralVarKind::Integer),
            (false, true) => Some(LiteralVarKind::Float),
            _ => None,
        };
        if let Some(kind) = kind {
            if let TypeTerm::Var(variable) = self.resolve_term(&term) {
                self.literal_vars.entry(variable).or_insert(kind);
            }
        }
        self.schedule(Constraint::LiteralFit {
            literal: value,
            term,
            span,
        });
    }

    pub fn conversion(&mut self, operand: TypeTerm, target: NumericType, span: Span) -> TypeTerm {
        self.schedule(Constraint::ExplicitNumeric {
            term: operand,
            target,
            span,
        });
        TypeTerm::Resolved(target.type_id())
    }

    pub fn default_if_unconstrained(&mut self, var: TypeVarId, default: TypeId, span: Span) {
        self.schedule(Constraint::DefaultIfUnconstrained { var, default, span });
    }

    pub fn field_projection(
        &mut self,
        base: TypeTerm,
        field: FieldId,
        result: TypeTerm,
        span: Span,
    ) {
        self.schedule(Constraint::SelectField {
            base,
            field,
            result,
            span,
        });
    }

    pub fn field_by_name(
        &mut self,
        base: TypeTerm,
        type_hint: Option<TypeDefId>,
        name: SymbolId,
        result: TypeTerm,
        span: Span,
    ) {
        self.schedule(Constraint::FieldByName {
            base,
            hint: type_hint,
            name,
            result,
            span,
        });
    }

    pub fn variant_projection(
        &mut self,
        base: TypeTerm,
        variant: VariantId,
        index: Option<usize>,
        result: TypeTerm,
        span: Span,
    ) {
        self.schedule(Constraint::VariantProjection {
            base,
            variant,
            index,
            result,
            span,
        });
    }

    pub fn variant_field(
        &mut self,
        base: TypeTerm,
        variant: VariantId,
        index: usize,
        result: TypeTerm,
        span: Span,
    ) {
        self.variant_projection(base, variant, Some(index), result, span);
    }

    pub fn variant_payload(
        &mut self,
        base: TypeTerm,
        variant: VariantId,
        result: TypeTerm,
        span: Span,
    ) {
        self.variant_projection(base, variant, None, result, span);
    }

    pub fn tuple_field(&mut self, base: TypeTerm, index: usize, result: TypeTerm, span: Span) {
        self.schedule(Constraint::TupleField {
            base,
            index,
            result,
            span,
        });
    }

    pub fn array_literal(&mut self, element: TypeTerm, length: usize, span: Span) -> TypeTerm {
        let result = TypeTerm::Var(self.fresh_var(span, VarOrigin::ArrayLiteral));
        self.schedule(Constraint::ArrayLiteral {
            element,
            length,
            result: result.clone(),
            span,
        });
        result
    }

    pub fn index_place(&mut self, container: TypeTerm, index: TypeTerm, span: Span) -> TypeTerm {
        self.index_projection(container, index, span, true)
    }

    pub(crate) fn index_projection(
        &mut self,
        container: TypeTerm,
        index: TypeTerm,
        span: Span,
        autoderef: bool,
    ) -> TypeTerm {
        self.integer_only(index.clone(), span);
        let result = TypeTerm::Var(self.fresh_var(span, "index result"));
        self.schedule(Constraint::IndexPlace {
            autoderef,
            container,
            index,
            result: result.clone(),
            span,
        });
        result
    }

    pub fn slice_place(&mut self, container: TypeTerm, span: Span) -> TypeTerm {
        self.slice_projection(container, span, true)
    }

    pub(crate) fn slice_projection(
        &mut self,
        container: TypeTerm,
        span: Span,
        autoderef: bool,
    ) -> TypeTerm {
        let result = TypeTerm::Var(self.fresh_var(span, "slice result"));
        self.schedule(Constraint::SlicePlace {
            autoderef,
            container,
            result: result.clone(),
            span,
        });
        result
    }

    pub fn call<C: Into<ArgumentConvention>>(
        &mut self,
        callee: TypeTerm,
        arguments: Vec<TypeTerm>,
        result: TypeTerm,
        conventions: Vec<C>,
        span: Span,
    ) {
        let conventions = conventions.into_iter().map(Into::into).collect();
        self.schedule(Constraint::Call {
            callee,
            arguments,
            result,
            conventions,
            span,
        });
    }

    pub fn closure_expected(&mut self, closure: TypeTerm, expected: TypeTerm) {
        let span = self.term_span(&[&closure, &expected]);
        self.closure_expected_at(closure, expected, span);
    }

    pub fn closure_expected_at(&mut self, closure: TypeTerm, expected: TypeTerm, span: Span) {
        self.schedule(Constraint::ClosureExpected {
            closure,
            expected,
            span,
        });
    }

    pub fn closure_annotation(
        &mut self,
        closure: TypeTerm,
        parameters: Vec<TypeTerm>,
        result: Option<TypeTerm>,
        span: Span,
    ) {
        self.schedule(Constraint::ClosureAnnotation {
            closure,
            parameters,
            result,
            span,
        });
    }

    pub fn closure_result(&mut self, body: BodyId, result: TypeTerm) {
        self.closure_results.insert(body, result);
    }

    /// The result type recorded for a closure body, when it is known.
    pub fn closure_result_type(&self, body: BodyId) -> Option<&TypeTerm> {
        self.closure_results.get(&body)
    }

    pub(crate) fn closure_captures(&mut self, body: BodyId, captures: Vec<TypeTerm>) {
        self.closure_captures.push((body, captures));
    }

    /// Default unproduced value components to bottom after contextual inference.
    ///
    /// A closure's result is inferred from its body when no expected callable
    /// shape supplies one. An error-only body such as `Result::Err(E::Bad)`
    /// constrains the error edge but never produces an `Ok` payload, so that
    /// component has no value evidence. The `vacant` contract only requires a
    /// `Result` result; annotating the payload is unnecessary when the body can
    /// never return it. Variables that belong to closure parameters or capture
    /// fields are excluded: those need an annotation or contextual type even
    /// though they also appear in the result.
    pub fn closure_result_default(
        &mut self,
        result: TypeTerm,
        span: Span,
        excluded: Vec<TypeVarId>,
    ) {
        self.bottom_default(result, span, excluded);
    }

    pub(crate) fn bottom_default(
        &mut self,
        result: TypeTerm,
        span: Span,
        excluded: Vec<TypeVarId>,
    ) {
        self.bottom_defaults.push((result, span, excluded));
    }

    pub fn generator_constructor(
        &mut self,
        body: BodyId,
        arguments: Vec<TypeTerm>,
        yielded: TypeTerm,
        frame: TypeTerm,
    ) -> TypeTerm {
        let span = self.term_span(&[&frame]);
        self.generator_constructor_at(body, arguments, yielded, frame, span)
    }

    pub fn generator_constructor_at(
        &mut self,
        body: BodyId,
        arguments: Vec<TypeTerm>,
        yielded: TypeTerm,
        frame: TypeTerm,
        span: Span,
    ) -> TypeTerm {
        self.yielded_types.insert(body, yielded);
        if let Err(error) = self.unify(
            frame.clone(),
            TypeTerm::GeneratorFrame { body, arguments },
            span,
            ExpectedSource::Other("generator constructor".to_owned()),
        ) {
            self.forced_errors.push(error);
        }
        frame
    }

    fn yielded_iterator_item(
        &mut self,
        body: BodyId,
        item: &TypeTerm,
        span: Span,
    ) -> Result<(), InferenceError> {
        let yielded = self
            .yielded_types
            .get(&body)
            .cloned()
            .ok_or(InferenceError::GeneratorYieldUnknown { span, body })?;
        self.unify(
            item.clone(),
            yielded,
            span,
            ExpectedSource::Other("iterator yielded".to_owned()),
        )
    }

    fn classify_iterator(
        &mut self,
        source: &TypeTerm,
        item: &TypeTerm,
        span: Span,
        types: Option<&TypeInterner>,
    ) -> Result<Option<IteratorKind>, InferenceError> {
        let shape = match types {
            Some(types) => self.term_shape(source, types),
            None => self.snapshot_shape(source),
        };
        self.classify_iterator_shape(&shape, item, span, types)
    }

    fn classify_iterator_shape(
        &mut self,
        shape: &TypeTerm,
        item: &TypeTerm,
        span: Span,
        types: Option<&TypeInterner>,
    ) -> Result<Option<IteratorKind>, InferenceError> {
        match shape {
            TypeTerm::Var(_) => Ok(None),
            TypeTerm::Resolved(_) => {
                if types.is_some() {
                    Err(InferenceError::IteratorSourceInvalid {
                        span,
                        term: shape.clone(),
                    })
                } else {
                    Ok(None)
                }
            }
            TypeTerm::Internal(_) => Err(InferenceError::IteratorSourceInvalid {
                span,
                term: shape.clone(),
            }),
            TypeTerm::Nominal {
                definition,
                arguments,
            } => {
                let builtin = self
                    .definitions
                    .type_def(*definition)
                    .and_then(|definition| definition.builtin());
                match builtin {
                    Some(BuiltinType::Range) => {
                        let bound = arguments.first().cloned().ok_or_else(|| {
                            InferenceError::IteratorSourceInvalid {
                                span,
                                term: shape.clone(),
                            }
                        })?;
                        self.integer_only(bound.clone(), span);
                        self.unify(
                            item.clone(),
                            bound,
                            span,
                            ExpectedSource::Other("iterator item".to_owned()),
                        )?;
                        Ok(Some(IteratorKind::Range))
                    }
                    Some(BuiltinType::Array) => {
                        let element = arguments.first().cloned().ok_or_else(|| {
                            InferenceError::IteratorSourceInvalid {
                                span,
                                term: shape.clone(),
                            }
                        })?;
                        self.unify(
                            item.clone(),
                            element,
                            span,
                            ExpectedSource::Other("iterator item".to_owned()),
                        )?;
                        Ok(Some(IteratorKind::Owned))
                    }
                    _ => Err(InferenceError::IteratorSourceInvalid {
                        span,
                        term: shape.clone(),
                    }),
                }
            }
            TypeTerm::InlineArray { element, .. } => {
                self.unify(
                    item.clone(),
                    (**element).clone(),
                    span,
                    ExpectedSource::Other("iterator item".to_owned()),
                )?;
                Ok(Some(IteratorKind::Owned))
            }
            TypeTerm::Slice { element } => {
                self.unify(
                    item.clone(),
                    (**element).clone(),
                    span,
                    ExpectedSource::Other("iterator item".to_owned()),
                )?;
                Ok(Some(IteratorKind::Shared))
            }
            TypeTerm::Reference { mode, target } => {
                let target_shape = match types {
                    Some(types) => self.term_shape(target, types),
                    None => self.snapshot_shape(target),
                };
                match &target_shape {
                    TypeTerm::Slice { element } => {
                        let item_term = TypeTerm::Reference {
                            mode: *mode,
                            target: element.clone(),
                        };
                        self.unify(
                            item.clone(),
                            item_term,
                            span,
                            ExpectedSource::Other("iterator item".to_owned()),
                        )?;
                        Ok(Some(match mode {
                            RefMode::Shared => IteratorKind::Shared,
                            RefMode::Exclusive => IteratorKind::Exclusive,
                        }))
                    }
                    TypeTerm::Nominal {
                        definition,
                        arguments,
                    } => {
                        let builtin = self
                            .definitions
                            .type_def(*definition)
                            .and_then(|definition| definition.builtin());
                        if builtin == Some(BuiltinType::Array) {
                            let element = arguments.first().cloned().ok_or_else(|| {
                                InferenceError::IteratorSourceInvalid {
                                    span,
                                    term: shape.clone(),
                                }
                            })?;
                            let item_term = TypeTerm::Reference {
                                mode: *mode,
                                target: Box::new(element),
                            };
                            self.unify(
                                item.clone(),
                                item_term,
                                span,
                                ExpectedSource::Other("iterator item".to_owned()),
                            )?;
                            Ok(Some(match mode {
                                RefMode::Shared => IteratorKind::Shared,
                                RefMode::Exclusive => IteratorKind::Exclusive,
                            }))
                        } else {
                            Err(InferenceError::IteratorSourceInvalid {
                                span,
                                term: shape.clone(),
                            })
                        }
                    }
                    TypeTerm::InlineArray { element, .. } => {
                        let item_term = TypeTerm::Reference {
                            mode: *mode,
                            target: element.clone(),
                        };
                        self.unify(
                            item.clone(),
                            item_term,
                            span,
                            ExpectedSource::Other("iterator item".to_owned()),
                        )?;
                        Ok(Some(match mode {
                            RefMode::Shared => IteratorKind::Shared,
                            RefMode::Exclusive => IteratorKind::Exclusive,
                        }))
                    }
                    TypeTerm::GeneratorFrame { body, .. } => {
                        if *mode != RefMode::Exclusive {
                            return Err(InferenceError::IteratorSourceInvalid {
                                span,
                                term: shape.clone(),
                            });
                        }
                        self.yielded_iterator_item(*body, item, span)?;
                        Ok(Some(IteratorKind::Exclusive))
                    }
                    TypeTerm::Var(_) => Ok(None),
                    _ => Err(InferenceError::IteratorSourceInvalid {
                        span,
                        term: shape.clone(),
                    }),
                }
            }
            TypeTerm::GeneratorFrame { body, .. } => {
                self.yielded_iterator_item(*body, item, span)?;
                Ok(Some(IteratorKind::Exclusive))
            }
            _ => Err(InferenceError::IteratorSourceInvalid {
                span,
                term: shape.clone(),
            }),
        }
    }

    pub fn iterator(&mut self, source: TypeTerm, item: TypeTerm, span: Span) -> IteratorKind {
        match self.classify_iterator(&source, &item, span, None) {
            Ok(Some(kind)) => kind,
            Ok(None) => {
                self.schedule(Constraint::IteratorSource { source, item, span });
                IteratorKind::Owned
            }
            Err(error) => {
                self.forced_errors.push(error);
                IteratorKind::Owned
            }
        }
    }

    pub fn branch_result(
        &mut self,
        arms: Vec<TypeTerm>,
        expected: TypeTerm,
        span: Span,
    ) -> TypeTerm {
        let key = self.alloc_auto_key();
        self.branch_result_with_key(key, arms, expected.clone(), span);
        expected
    }

    pub fn branch_result_with_key(
        &mut self,
        key: RequestKey,
        arms: Vec<TypeTerm>,
        expected: TypeTerm,
        span: Span,
    ) {
        self.branch_records.push((key, expected.clone(), span));
        self.schedule(Constraint::BranchResult {
            arms,
            expected,
            require_void: false,
            span,
        });
    }

    pub fn if_without_else(&mut self, arm: TypeTerm, expected: TypeTerm, span: Span) -> TypeTerm {
        let key = self.alloc_auto_key();
        self.branch_records.push((key, expected.clone(), span));
        self.schedule(Constraint::BranchResult {
            arms: vec![arm],
            expected: expected.clone(),
            require_void: true,
            span,
        });
        expected
    }

    /// Check the inferred result after defaulting. A semicolon must not
    /// force an unconstrained generic result or numeric literal to be void.
    pub(crate) fn statement_result(&mut self, term: TypeTerm, span: Span) {
        self.statement_results.push((term, span));
    }

    pub fn return_value(&mut self, value: TypeTerm, function_result: TypeTerm, span: Span) {
        self.equalize(
            value,
            function_result,
            span,
            ExpectedSource::Other("return".to_owned()),
        );
    }

    pub fn return_bare(&mut self, function_result: TypeTerm, span: Span) {
        self.schedule(Constraint::RequireVoid {
            term: function_result,
            span,
        });
    }

    pub fn generator_return(&mut self, function_result: TypeTerm, span: Span) {
        self.return_bare(function_result, span);
    }

    /// Unify one `yield` operand with the generator's declared yielded type.
    pub fn generator_yield(&mut self, value: TypeTerm, yielded: TypeTerm, span: Span) {
        self.equalize(
            value,
            yielded,
            span,
            ExpectedSource::Other("yield".to_owned()),
        );
    }

    pub fn defer_copy_shape(&mut self, term: TypeTerm, span: Span) -> RequestKey {
        let key = self.alloc_auto_key();
        self.defer_copy_shape_with_key(key, term, span);
        key
    }

    pub fn defer_copy_shape_with_key(&mut self, key: RequestKey, term: TypeTerm, span: Span) {
        self.copy_requests.insert(key, (term, span));
    }

    pub fn request(&mut self, request: TypeRequest) -> RequestKey {
        let key = request.key();
        self.requests.insert(key, request);
        key
    }

    pub fn request_select_field(
        &mut self,
        key: RequestKey,
        base: TypeTerm,
        field: FieldSymbol,
        result: TypeTerm,
        span: Span,
    ) -> RequestKey {
        self.request(TypeRequest::SelectField {
            key,
            base,
            field,
            result,
            span,
        })
    }

    pub fn request_read_place(
        &mut self,
        key: RequestKey,
        place: TypeTerm,
        result: TypeTerm,
        mode: ReadMode,
        span: Span,
    ) -> RequestKey {
        self.request(TypeRequest::ReadPlace {
            key,
            place,
            result,
            mode,
            span,
        })
    }

    pub fn request_array_literal(
        &mut self,
        key: RequestKey,
        element: TypeTerm,
        length: usize,
        result: TypeTerm,
        span: Span,
    ) -> RequestKey {
        self.request(TypeRequest::ArrayLiteral {
            key,
            element,
            length,
            result,
            span,
        })
    }

    pub fn request_iterate(
        &mut self,
        key: RequestKey,
        source: TypeTerm,
        item: TypeTerm,
        kind_var: TypeTerm,
        span: Span,
    ) -> RequestKey {
        self.request(TypeRequest::Iterate {
            key,
            source,
            item,
            kind_var,
            span,
        })
    }

    pub fn materialize(
        &self,
        term: &TypeTerm,
        types: &mut TypeInterner,
    ) -> Result<TypeId, InferenceError> {
        let term = self.resolve_term(term);
        match term {
            TypeTerm::Var(variable) => {
                let span = self.variable_span(variable).unwrap_or_else(Span::synthetic);
                Err(InferenceError::MissingTypeInfo {
                    span,
                    variables: vec![variable],
                    related: Vec::new(),
                })
            }
            TypeTerm::Resolved(ty) => Ok(ty),
            TypeTerm::Parameter(parameter) => Ok(types.parameter(parameter)),
            TypeTerm::Tuple(elements) => {
                let elements = elements
                    .iter()
                    .map(|element| self.materialize(element, types))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(types.tuple(elements))
            }
            TypeTerm::InlineArray { element, length } => {
                let element = self.materialize(&element, types)?;
                Ok(types.inline_array(element, length))
            }
            TypeTerm::Slice { element } => {
                let element = self.materialize(&element, types)?;
                Ok(types.slice(element))
            }
            TypeTerm::Reference { mode, target } => {
                let target = self.materialize(&target, types)?;
                Ok(types.reference(mode, target))
            }
            TypeTerm::Nominal {
                definition,
                arguments,
            } => {
                if let Some(expected) = self.definitions.generic_arity(definition) {
                    if expected != arguments.len() {
                        let span = arguments
                            .iter()
                            .flat_map(TypeTerm::variables)
                            .next()
                            .and_then(|variable| self.variable_span(variable))
                            .unwrap_or_else(Span::synthetic);
                        return Err(InferenceError::ArityMismatch {
                            span,
                            definition,
                            expected,
                            actual: arguments.len(),
                        });
                    }
                }
                let arguments = arguments
                    .iter()
                    .map(|argument| self.materialize(argument, types))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(types.nominal(definition, arguments))
            }
            TypeTerm::Function {
                parameters,
                vacancies,
                result,
            } => {
                let parameters = parameters
                    .iter()
                    .enumerate()
                    .map(|(index, parameter)| {
                        self.materialize(parameter, types)
                            .map(|passing_type| ParameterContract {
                                passing_type,
                                permits_vacancy_on_error: vacancies
                                    .get(index)
                                    .copied()
                                    .unwrap_or(false),
                            })
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let result = self.materialize(&result, types)?;
                Ok(types.intern_function_shape(parameters, result))
            }
            TypeTerm::Closure {
                body,
                arguments,
                vacancies,
            } => {
                let arguments = arguments
                    .iter()
                    .map(|argument| self.materialize(argument, types))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(types.closure(body, arguments, vacancies.clone()))
            }
            TypeTerm::GeneratorFrame { body, arguments } => {
                let arguments = arguments
                    .iter()
                    .map(|argument| self.materialize(argument, types))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(types.generator_frame(body, arguments))
            }
            TypeTerm::Internal(internal) => Ok(types.internal(internal)),
        }
    }

    pub fn solve(&mut self, types: &mut TypeInterner) -> InferenceResult {
        let mut errors = Vec::new();
        let mut incomplete = None;
        let mut substitution = BTreeMap::new();
        let mut resolved_requests = BTreeMap::new();
        let mut branch_types = BTreeMap::new();
        let mut copy_decisions = BTreeMap::new();

        let outcome = if let Some(span) = self.limit_hit {
            Err(InferenceError::LimitExceeded(
                self.make_incomplete(IncompleteReason::ConstraintLimit, span),
            ))
        } else {
            self.drive(types, &mut resolved_requests)
        };

        match outcome {
            Ok(()) => {
                if let Err(error) = self.apply_bottom_defaults(types) {
                    errors.push(error);
                }
                for (term, span) in &self.statement_results {
                    match self.materialize(term, types) {
                        Ok(ty) if ty == types.void() || ty == types.never() => {}
                        Ok(ty) => errors.push(InferenceError::UnusedValue { span: *span, ty }),
                        Err(error) => errors.push(error),
                    }
                }
                // A closure can capture an earlier closure. Registration follows
                // construction order, so its dependencies have been classified.
                for (body, captures) in &self.closure_captures {
                    let copyable = captures.iter().all(|capture| {
                        self.materialize(capture, types).is_ok_and(|ty| {
                            properties::is_copyable_shape(self.definitions, types, ty)
                        })
                    });
                    self.definitions.set_closure_copyable(*body, copyable);
                }
                for (&key, request) in &resolved_requests {
                    if let ResolvedRequest::ReadPlace { place, mode, .. } = request {
                        if mode.needs_copyability() {
                            copy_decisions.insert(
                                key,
                                properties::is_copyable_shape(self.definitions, types, *place),
                            );
                        }
                    }
                }

                for (key, term, span) in self.branch_records.clone() {
                    match self.materialize(&term, types) {
                        Ok(ty) => {
                            branch_types.insert(key, ty);
                        }
                        Err(error) => {
                            errors.push(error);
                        }
                    }
                    let _ = span;
                }

                for (key, (term, span)) in self.copy_requests.clone() {
                    match self.materialize(&term, types) {
                        Ok(ty) => {
                            let copyable =
                                properties::is_copyable_shape(self.definitions, types, ty);
                            copy_decisions.insert(key, copyable);
                            if !copyable {
                                errors.push(InferenceError::CopyNotAllowed {
                                    span,
                                    term: TypeTerm::from_type(ty, types),
                                    detail: copy_detail(&term),
                                });
                            }
                        }
                        Err(error) => {
                            copy_decisions.insert(key, false);
                            errors.push(error);
                        }
                    }
                }

                if !self.requests.is_empty() {
                    errors.push(self.unresolved_request_error());
                }

                errors.extend(std::mem::take(&mut self.forced_errors));

                match self.build_substitution(types) {
                    Ok(map) => substitution = map,
                    Err(error) => errors.push(error),
                }
            }
            Err(InferenceError::LimitExceeded(limit)) => {
                incomplete = Some(limit.clone());
                errors.push(InferenceError::LimitExceeded(limit));
            }
            Err(error) => {
                errors.push(error);
                // Keep all known bindings so that unresolved locals do not
                // hide the primary error during finalization.
                substitution = self.build_substitution_partial(types);
            }
        }

        let diagnostics = errors
            .iter()
            .map(InferenceError::to_diagnostic)
            .collect::<Vec<_>>();

        InferenceResult {
            resolved_count: substitution.len(),
            substitution,
            diagnostics,
            incomplete,
            errors,
            resolved_requests,
            copy_decisions,
            branch_types,
        }
    }

    fn drive(
        &mut self,
        types: &mut TypeInterner,
        resolved: &mut BTreeMap<RequestKey, ResolvedRequest>,
    ) -> Result<(), InferenceError> {
        // Lowering probes use the bindings in a partial solution. A failed
        // constraint must not discard the types of later expressions.
        let mut first_error = None;
        loop {
            self.run_worklist(types, &mut first_error)?;
            if self.resolve_requests(types, resolved, &mut first_error)? {
                continue;
            }
            if let Some(error) = first_error {
                return Err(error);
            }
            if !self.pending.is_empty() {
                return Err(self.missing_from_pending());
            }
            break;
        }
        Ok(())
    }

    fn resolve_requests(
        &mut self,
        types: &mut TypeInterner,
        resolved: &mut BTreeMap<RequestKey, ResolvedRequest>,
        first_error: &mut Option<InferenceError>,
    ) -> Result<bool, InferenceError> {
        let keys = self.requests.keys().copied().collect::<Vec<_>>();
        let mut progressed = false;
        for key in keys {
            let Some(request) = self.requests.get(&key).cloned() else {
                continue;
            };
            let span = request.span();
            self.scheduled += 1;
            if self.scheduled > self.limits.max_constraints {
                self.limit_hit = Some(span);
                return Err(InferenceError::LimitExceeded(
                    self.make_incomplete(IncompleteReason::ConstraintLimit, span),
                ));
            }
            match self.resolve_request(&request, types) {
                Ok(None) => continue,
                Ok(Some(entry)) => {
                    resolved.insert(key, entry);
                }
                Err(error) => {
                    first_error.get_or_insert(error);
                }
            }
            self.requests.remove(&key);
            progressed = true;
        }
        Ok(progressed)
    }

    fn resolve_request(
        &mut self,
        request: &TypeRequest,
        types: &mut TypeInterner,
    ) -> Result<Option<ResolvedRequest>, InferenceError> {
        match request {
            TypeRequest::SelectField {
                base,
                field,
                result,
                span,
                ..
            } => {
                let shape = self.term_shape(base, types);
                if matches!(shape, TypeTerm::Var(_)) {
                    return Ok(None);
                }
                let (_, field_id, field_term) =
                    self.projected_field_by_name_term(&shape, *field, *span, types)?;
                self.unify(
                    result.clone(),
                    field_term,
                    *span,
                    ExpectedSource::Other("field projection".to_owned()),
                )?;
                let Ok(base_ty) = self.materialize(&shape, types) else {
                    return Ok(None);
                };
                let Ok(result_ty) = self.materialize(result, types) else {
                    return Ok(None);
                };
                Ok(Some(ResolvedRequest::SelectField {
                    base: base_ty,
                    field: field_id,
                    result: result_ty,
                    span: *span,
                }))
            }
            TypeRequest::ReadPlace {
                place,
                result,
                mode,
                span,
                ..
            } => {
                let shape = self.term_shape(place, types);
                if matches!(shape, TypeTerm::Var(_)) {
                    return Ok(None);
                }
                let Ok(place_ty) = self.materialize(&shape, types) else {
                    return Ok(None);
                };
                self.unify(
                    result.clone(),
                    shape,
                    *span,
                    ExpectedSource::Other("read place".to_owned()),
                )?;
                let Ok(result_ty) = self.materialize(result, types) else {
                    return Ok(None);
                };
                Ok(Some(ResolvedRequest::ReadPlace {
                    place: place_ty,
                    result: result_ty,
                    mode: *mode,
                    span: *span,
                }))
            }
            TypeRequest::ArrayLiteral {
                element,
                length,
                result,
                span,
                ..
            } => {
                let mut shape = self.term_shape(result, types);
                if matches!(shape, TypeTerm::Var(_)) {
                    if *length == 0 {
                        return Ok(None);
                    }
                    let Some(array_definition) =
                        self.definitions.prelude_type_ids().map(|ids| ids.array)
                    else {
                        return Ok(None);
                    };
                    self.unify(
                        result.clone(),
                        TypeTerm::Nominal {
                            definition: array_definition,
                            arguments: vec![element.clone()],
                        },
                        *span,
                        ExpectedSource::Contextual,
                    )?;
                    shape = self.term_shape(result, types);
                }
                match shape {
                    TypeTerm::Nominal {
                        definition,
                        arguments,
                    } => {
                        let builtin = self
                            .definitions
                            .type_def(definition)
                            .and_then(|definition| definition.builtin());
                        if builtin != Some(BuiltinType::Array) {
                            return Err(InferenceError::NotProjectable {
                                span: *span,
                                term: TypeTerm::Nominal {
                                    definition,
                                    arguments,
                                },
                                operation: "array literal",
                            });
                        }
                        let Some(array_element) = arguments.first().cloned() else {
                            return Err(InferenceError::NotProjectable {
                                span: *span,
                                term: TypeTerm::Nominal {
                                    definition,
                                    arguments,
                                },
                                operation: "array literal",
                            });
                        };
                        self.unify(
                            element.clone(),
                            array_element,
                            *span,
                            ExpectedSource::Other("array literal".to_owned()),
                        )?;
                    }
                    TypeTerm::InlineArray {
                        element: expected_element,
                        length: expected_length,
                    } => {
                        if expected_length != *length as u64 {
                            return Err(InferenceError::ArrayLengthMismatch {
                                span: *span,
                                expected: expected_length,
                                actual: *length,
                            });
                        }
                        self.unify(
                            element.clone(),
                            *expected_element,
                            *span,
                            ExpectedSource::Other("array literal".to_owned()),
                        )?;
                    }
                    other => {
                        return Err(InferenceError::NotProjectable {
                            span: *span,
                            term: other,
                            operation: "array literal",
                        });
                    }
                }
                let Ok(element_ty) = self.materialize(element, types) else {
                    return Ok(None);
                };
                let Ok(result_ty) = self.materialize(result, types) else {
                    return Ok(None);
                };
                Ok(Some(ResolvedRequest::ArrayLiteral {
                    element: element_ty,
                    length: *length,
                    result: result_ty,
                    span: *span,
                }))
            }
            TypeRequest::Iterate {
                source,
                item,
                kind_var,
                span,
                ..
            } => match self.classify_iterator(source, item, *span, Some(types))? {
                None => Ok(None),
                Some(kind) => {
                    let kind_shape = self.term_shape(kind_var, types);
                    if matches!(kind_shape, TypeTerm::Var(_)) {
                        self.unify(
                            kind_var.clone(),
                            TypeTerm::Resolved(types.internal(InternalType::IteratorState)),
                            *span,
                            ExpectedSource::Other("iterator kind".to_owned()),
                        )?;
                    }
                    let Ok(source_ty) = self.materialize(source, types) else {
                        return Ok(None);
                    };
                    let Ok(item_ty) = self.materialize(item, types) else {
                        return Ok(None);
                    };
                    Ok(Some(ResolvedRequest::Iterate {
                        source: source_ty,
                        item: item_ty,
                        kind,
                        span: *span,
                    }))
                }
            },
        }
    }

    fn unresolved_request_error(&self) -> InferenceError {
        let mut spans = Vec::new();
        let mut variables = BTreeSet::new();
        for request in self.requests.values() {
            spans.push(request.span());
            for term in request.terms() {
                for variable in term.variables() {
                    let root = self.root(variable);
                    if self.vars[root.index()].binding.is_none() {
                        variables.insert(root);
                    }
                }
            }
        }
        spans.sort();
        spans.dedup();
        let span = spans.first().copied().unwrap_or_else(Span::synthetic);
        let related = spans.into_iter().skip(1).collect();
        InferenceError::MissingTypeInfo {
            span,
            variables: variables.into_iter().collect(),
            related,
        }
    }

    fn run_worklist(
        &mut self,
        types: &mut TypeInterner,
        first_error: &mut Option<InferenceError>,
    ) -> Result<(), InferenceError> {
        loop {
            if self.iterations >= self.limits.max_iterations {
                let span = self
                    .pending
                    .front()
                    .map(Constraint::span)
                    .unwrap_or_else(Span::synthetic);
                return Err(InferenceError::LimitExceeded(
                    self.make_incomplete(IncompleteReason::IterationLimit, span),
                ));
            }
            self.iterations += 1;

            if self.pending.is_empty() {
                break;
            }

            let count = self.pending.len();
            for _ in 0..count {
                let constraint = self
                    .pending
                    .pop_front()
                    .expect("worklist length was just measured");
                match self.process(constraint.clone(), types) {
                    Ok(Step::Done) => {}
                    Ok(Step::Deferred) => self.pending.push_back(constraint),
                    Err(error) => {
                        first_error.get_or_insert(error);
                    }
                }
            }

            if self.pending.is_empty() {
                break;
            }

            if self.pending.len() == count && !self.apply_defaults(types)? {
                break;
            }
        }

        Ok(())
    }

    fn process(
        &mut self,
        constraint: Constraint,
        types: &mut TypeInterner,
    ) -> Result<Step, InferenceError> {
        match constraint {
            Constraint::Equality {
                lhs,
                rhs,
                invariant,
                span,
                source,
            } => {
                if invariant {
                    self.unify_invariant(lhs, rhs, span, source)?;
                } else {
                    self.unify(lhs, rhs, span, source)?;
                }
                Ok(Step::Done)
            }
            Constraint::Numeric {
                term,
                span,
                admissible,
            } => {
                let resolved = self.resolve_term(&term);
                if matches!(resolved, TypeTerm::Var(_)) {
                    return Ok(Step::Deferred);
                }
                if self.is_never_term(&resolved) {
                    return Ok(Step::Done);
                }
                self.check_numeric(types, &resolved, span, admissible)?;
                Ok(Step::Done)
            }
            Constraint::LiteralFit {
                literal,
                term,
                span,
            } => {
                let resolved = self.resolve_term(&term);
                if matches!(resolved, TypeTerm::Var(_)) {
                    return Ok(Step::Deferred);
                }
                self.check_literal(types, &literal, &resolved, span)?;
                Ok(Step::Done)
            }
            Constraint::ExplicitNumeric {
                term,
                target: _,
                span,
            } => {
                let resolved = self.resolve_term(&term);
                if matches!(resolved, TypeTerm::Var(_)) {
                    return Ok(Step::Deferred);
                }
                if self
                    .check_numeric(types, &resolved, span, NumericAdmission::Any)
                    .is_err()
                {
                    return Err(InferenceError::InvalidConversion {
                        span,
                        operand: resolved,
                    });
                }
                Ok(Step::Done)
            }
            Constraint::DefaultIfUnconstrained { var, .. } => {
                let root = self.find(var);
                if self.vars[root.index()].binding.is_some() {
                    Ok(Step::Done)
                } else {
                    Ok(Step::Deferred)
                }
            }
            Constraint::SelectField {
                base,
                field,
                result,
                span,
            } => {
                let shape = self.term_shape(&base, types);
                if matches!(shape, TypeTerm::Var(_)) {
                    return Ok(Step::Deferred);
                }
                let (_, field_term) = self.projected_field_term(&shape, field, span, types)?;
                self.unify(
                    result,
                    field_term,
                    span,
                    ExpectedSource::Other("field projection".to_owned()),
                )?;
                Ok(Step::Done)
            }
            Constraint::FieldByName {
                base,
                hint,
                name,
                result,
                span,
            } => {
                let mut shape = self.term_shape(&base, types);
                if matches!(shape, TypeTerm::Var(_)) {
                    let Some(hint) = hint else {
                        return Ok(Step::Deferred);
                    };
                    let arity = self.definitions.generic_arity(hint).unwrap_or(0);
                    let arguments = (0..arity)
                        .map(|_| TypeTerm::Var(self.fresh_var(span, "field hint")))
                        .collect();
                    self.unify(
                        base.clone(),
                        TypeTerm::Nominal {
                            definition: hint,
                            arguments,
                        },
                        span,
                        ExpectedSource::Contextual,
                    )?;
                    shape = self.term_shape(&base, types);
                }
                let (_, _, field_term) =
                    self.projected_field_by_name_term(&shape, name, span, types)?;
                self.unify(
                    result,
                    field_term,
                    span,
                    ExpectedSource::Other("field projection".to_owned()),
                )?;
                Ok(Step::Done)
            }
            Constraint::VariantProjection {
                base,
                variant,
                index,
                result,
                span,
            } => {
                let shape = self.term_shape(&base, types);
                if matches!(shape, TypeTerm::Var(_)) {
                    return Ok(Step::Deferred);
                }
                let payload = self.projected_variant_term(&shape, variant, index, span, types)?;
                self.unify(
                    result,
                    payload,
                    span,
                    ExpectedSource::Other("variant projection".to_owned()),
                )?;
                Ok(Step::Done)
            }
            Constraint::TupleField {
                base,
                index,
                result,
                span,
            } => {
                let shape = self.term_shape(&base, types);
                if matches!(shape, TypeTerm::Var(_)) {
                    return Ok(Step::Deferred);
                }
                let TypeTerm::Tuple(elements) = shape else {
                    return Err(InferenceError::NotProjectable {
                        span,
                        term: shape,
                        operation: "tuple field",
                    });
                };
                let element =
                    elements
                        .get(index)
                        .cloned()
                        .ok_or(InferenceError::NotProjectable {
                            span,
                            term: TypeTerm::Tuple(elements),
                            operation: "tuple field",
                        })?;
                self.unify(
                    result,
                    element,
                    span,
                    ExpectedSource::Other("tuple field".to_owned()),
                )?;
                Ok(Step::Done)
            }
            Constraint::ArrayLiteral {
                element,
                length,
                result,
                span,
            } => {
                let shape = self.term_shape(&result, types);
                if matches!(shape, TypeTerm::Var(_)) {
                    return Ok(Step::Deferred);
                }
                match shape {
                    TypeTerm::Nominal {
                        definition,
                        arguments,
                    } => {
                        let builtin = self
                            .definitions
                            .type_def(definition)
                            .and_then(|definition| definition.builtin());
                        if builtin != Some(BuiltinType::Array) {
                            return Err(InferenceError::NotProjectable {
                                span,
                                term: TypeTerm::Nominal {
                                    definition,
                                    arguments,
                                },
                                operation: "array literal",
                            });
                        }
                        let Some(array_element) = arguments.first().cloned() else {
                            return Err(InferenceError::NotProjectable {
                                span,
                                term: TypeTerm::Nominal {
                                    definition,
                                    arguments,
                                },
                                operation: "array literal",
                            });
                        };
                        self.unify(
                            element,
                            array_element,
                            span,
                            ExpectedSource::Other("array literal".to_owned()),
                        )?;
                        Ok(Step::Done)
                    }
                    TypeTerm::InlineArray {
                        element: expected_element,
                        length: expected_length,
                    } => {
                        if expected_length != length as u64 {
                            return Err(InferenceError::ArrayLengthMismatch {
                                span,
                                expected: expected_length,
                                actual: length,
                            });
                        }
                        self.unify(
                            element,
                            *expected_element,
                            span,
                            ExpectedSource::Other("array literal".to_owned()),
                        )?;
                        Ok(Step::Done)
                    }
                    other => Err(InferenceError::NotProjectable {
                        span,
                        term: other,
                        operation: "array literal",
                    }),
                }
            }
            Constraint::IndexPlace {
                autoderef,
                container,
                index,
                result,
                span,
            } => {
                let container_shape = self.term_shape(&container, types);
                if matches!(container_shape, TypeTerm::Var(_)) {
                    return Ok(Step::Deferred);
                }
                // The index type is validated by the separate integer-only
                // constraint. Waiting for it here deadlocks with integer
                // literal fallback: both the index literal and the element
                // result can be unbound, and defaults would pick i64 for the
                // result before the container's element type is applied.
                let index_shape = self.term_shape(&index, types);
                if let TypeTerm::Resolved(ty) = &index_shape {
                    if !self.is_never_term(&index_shape)
                        && !matches!(types.get(*ty), Some(TypeKind::Integer(_)))
                    {
                        return Err(InferenceError::IntegerRequired {
                            span,
                            term: index_shape,
                        });
                    }
                }
                let (element, _) = self
                    .sequence_element(&container_shape, autoderef, types)
                    .ok_or(InferenceError::NotIndexable {
                        span,
                        term: container_shape,
                    })?;
                self.unify(
                    result,
                    element,
                    span,
                    ExpectedSource::Other("index".to_owned()),
                )?;
                Ok(Step::Done)
            }
            Constraint::SlicePlace {
                autoderef,
                container,
                result,
                span,
            } => {
                let shape = self.term_shape(&container, types);
                if matches!(shape, TypeTerm::Var(_)) {
                    return Ok(Step::Deferred);
                }
                let (element, mode) = self
                    .sequence_element(&shape, autoderef, types)
                    .ok_or(InferenceError::NotSliceable { span, term: shape })?;
                let mut slice = TypeTerm::Slice {
                    element: Box::new(element),
                };
                if let Some(mode) = mode {
                    slice = TypeTerm::Reference {
                        mode,
                        target: Box::new(slice),
                    };
                }
                self.unify(
                    result,
                    slice,
                    span,
                    ExpectedSource::Other("slice".to_owned()),
                )?;
                Ok(Step::Done)
            }
            Constraint::Call {
                callee,
                arguments,
                result,
                conventions,
                span,
            } => {
                let callee_shape = self.term_shape(&callee, types);
                if matches!(callee_shape, TypeTerm::Var(_)) {
                    return Ok(Step::Deferred);
                }
                if conventions.len() != arguments.len() {
                    return Err(InferenceError::CallArityMismatch {
                        span,
                        expected: conventions.len(),
                        actual: arguments.len(),
                    });
                }
                match callee_shape {
                    TypeTerm::Function {
                        parameters,
                        result: function_result,
                        ..
                    } => {
                        if parameters.len() != arguments.len() {
                            return Err(InferenceError::CallArityMismatch {
                                span,
                                expected: parameters.len(),
                                actual: arguments.len(),
                            });
                        }
                        for (argument, parameter) in arguments.into_iter().zip(parameters) {
                            self.unify(argument, parameter, span, ExpectedSource::CallArgument)?;
                        }
                        self.unify(result, *function_result, span, ExpectedSource::CallResult)?;
                        Ok(Step::Done)
                    }
                    TypeTerm::Closure {
                        body,
                        arguments: parameters,
                        ..
                    } => {
                        if parameters.len() != arguments.len() {
                            return Err(InferenceError::CallArityMismatch {
                                span,
                                expected: parameters.len(),
                                actual: arguments.len(),
                            });
                        }
                        for (argument, parameter) in arguments.into_iter().zip(parameters) {
                            self.unify(argument, parameter, span, ExpectedSource::CallArgument)?;
                        }
                        let body_result = match self.closure_results.get(&body).cloned() {
                            Some(existing) => existing,
                            None => {
                                self.closure_results.insert(body, result.clone());
                                result.clone()
                            }
                        };
                        self.unify(result, body_result, span, ExpectedSource::CallResult)?;
                        Ok(Step::Done)
                    }
                    other => Err(InferenceError::NotCallable { span, term: other }),
                }
            }
            Constraint::ClosureExpected {
                closure,
                expected,
                span,
            } => {
                let closure_shape = self.term_shape(&closure, types);
                let expected_shape = self.term_shape(&expected, types);
                if matches!(closure_shape, TypeTerm::Var(_))
                    || matches!(expected_shape, TypeTerm::Var(_))
                {
                    return Ok(Step::Deferred);
                }
                match (closure_shape, expected_shape) {
                    (
                        TypeTerm::Closure {
                            body,
                            arguments: closure_parameters,
                            vacancies: closure_vacancies,
                        },
                        TypeTerm::Function {
                            parameters,
                            vacancies,
                            result: expected_result,
                        },
                    ) => {
                        if closure_parameters.len() != parameters.len() {
                            return Err(InferenceError::CallArityMismatch {
                                span,
                                expected: parameters.len(),
                                actual: closure_parameters.len(),
                            });
                        }
                        self.unify_vacancies(&closure_vacancies, &vacancies, span)?;
                        self.unify_function_parameters(
                            closure_parameters,
                            parameters,
                            span,
                            ExpectedSource::Contextual,
                        )?;
                        self.closure_result_covariant(
                            body,
                            *expected_result,
                            span,
                            ExpectedSource::CallResult,
                        )?;
                        Ok(Step::Done)
                    }
                    (
                        TypeTerm::Closure {
                            arguments: closure_parameters,
                            vacancies: closure_vacancies,
                            ..
                        },
                        TypeTerm::Closure {
                            arguments: expected_parameters,
                            vacancies: expected_vacancies,
                            ..
                        },
                    ) => {
                        if closure_parameters.len() != expected_parameters.len() {
                            return Err(InferenceError::CallArityMismatch {
                                span,
                                expected: expected_parameters.len(),
                                actual: closure_parameters.len(),
                            });
                        }
                        self.unify_vacancies(&closure_vacancies, &expected_vacancies, span)?;
                        self.unify_function_parameters(
                            closure_parameters,
                            expected_parameters,
                            span,
                            ExpectedSource::Contextual,
                        )?;
                        Ok(Step::Done)
                    }
                    (
                        TypeTerm::Function {
                            parameters: closure_parameters,
                            vacancies: closure_vacancies,
                            result: closure_result,
                        },
                        TypeTerm::Function {
                            parameters: expected_parameters,
                            vacancies: expected_vacancies,
                            result: expected_result,
                        },
                    ) => {
                        if closure_parameters.len() != expected_parameters.len() {
                            return Err(InferenceError::CallArityMismatch {
                                span,
                                expected: expected_parameters.len(),
                                actual: closure_parameters.len(),
                            });
                        }
                        self.unify_vacancies(&closure_vacancies, &expected_vacancies, span)?;
                        self.unify_function_parameters(
                            closure_parameters,
                            expected_parameters,
                            span,
                            ExpectedSource::Contextual,
                        )?;
                        self.unify_covariant_result(
                            *closure_result,
                            *expected_result,
                            span,
                            ExpectedSource::CallResult,
                        )?;
                        Ok(Step::Done)
                    }
                    (left, right) => Err(InferenceError::mismatch(
                        span,
                        ExpectedSource::Other("closure expected".to_owned()),
                        left,
                        right,
                    )),
                }
            }
            Constraint::ClosureAnnotation {
                closure,
                parameters,
                result,
                span,
            } => {
                let closure_shape = self.term_shape(&closure, types);
                if matches!(closure_shape, TypeTerm::Var(_)) {
                    return Ok(Step::Deferred);
                }
                match closure_shape {
                    TypeTerm::Closure {
                        body,
                        arguments: closure_parameters,
                        ..
                    } => {
                        if closure_parameters.len() != parameters.len() {
                            return Err(InferenceError::CallArityMismatch {
                                span,
                                expected: parameters.len(),
                                actual: closure_parameters.len(),
                            });
                        }
                        self.unify_function_parameters(
                            closure_parameters,
                            parameters,
                            span,
                            ExpectedSource::Annotation,
                        )?;
                        if let Some(expected_result) = result {
                            self.closure_result_covariant(
                                body,
                                expected_result,
                                span,
                                ExpectedSource::Annotation,
                            )?;
                        }
                        Ok(Step::Done)
                    }
                    TypeTerm::Function {
                        parameters: closure_parameters,
                        result: closure_result,
                        ..
                    } => {
                        if closure_parameters.len() != parameters.len() {
                            return Err(InferenceError::CallArityMismatch {
                                span,
                                expected: parameters.len(),
                                actual: closure_parameters.len(),
                            });
                        }
                        self.unify_function_parameters(
                            closure_parameters,
                            parameters,
                            span,
                            ExpectedSource::Annotation,
                        )?;
                        if let Some(expected_result) = result {
                            self.unify_covariant_result(
                                *closure_result,
                                expected_result,
                                span,
                                ExpectedSource::Annotation,
                            )?;
                        }
                        Ok(Step::Done)
                    }
                    other => Err(InferenceError::NotCallable { span, term: other }),
                }
            }
            Constraint::IteratorSource { source, item, span } => {
                match self.classify_iterator(&source, &item, span, Some(types))? {
                    Some(_) => Ok(Step::Done),
                    None => Ok(Step::Deferred),
                }
            }
            Constraint::BranchResult {
                arms,
                expected,
                require_void,
                span,
            } => {
                let mut continues = false;
                for arm in &arms {
                    let shape = self.term_shape(arm, types);
                    match &shape {
                        TypeTerm::Var(_) => return Ok(Step::Deferred),
                        TypeTerm::Resolved(ty)
                            if matches!(types.get(*ty), Some(TypeKind::Never)) =>
                        {
                            continue;
                        }
                        _ => {}
                    }
                    if require_void {
                        let void = TypeTerm::Resolved(types.void());
                        self.unify(
                            shape,
                            void,
                            span,
                            ExpectedSource::Other("if without else".to_owned()),
                        )?;
                    } else {
                        // Keep the arm shape on the left so a closure value
                        // can satisfy an expected function shape.
                        self.unify(shape, expected.clone(), span, ExpectedSource::Branch)?;
                    }
                    continues = true;
                }
                if require_void {
                    let void = TypeTerm::Resolved(types.void());
                    self.unify(
                        expected,
                        void,
                        span,
                        ExpectedSource::Other("if without else".to_owned()),
                    )?;
                } else if !continues {
                    self.unify(
                        TypeTerm::Resolved(types.never()),
                        expected,
                        span,
                        ExpectedSource::Branch,
                    )?;
                }
                Ok(Step::Done)
            }
            Constraint::RequireVoid { term, span } => {
                let shape = self.term_shape(&term, types);
                if matches!(shape, TypeTerm::Var(_)) {
                    return Ok(Step::Deferred);
                }
                let void = TypeTerm::Resolved(types.void());
                self.unify(
                    void,
                    shape,
                    span,
                    ExpectedSource::Other("return".to_owned()),
                )?;
                Ok(Step::Done)
            }
        }
    }

    /// MIR projection bases already include the implicit source dereference.
    pub(crate) fn sequence_element(
        &self,
        container: &TypeTerm,
        autoderef: bool,
        types: &TypeInterner,
    ) -> Option<(TypeTerm, Option<RefMode>)> {
        let referent;
        let (base, mode) = match container {
            TypeTerm::Reference { mode, target } if autoderef => {
                referent = self.term_shape(target, types);
                (&referent, Some(*mode))
            }
            other => (other, None),
        };
        let element = match base {
            TypeTerm::Nominal {
                definition,
                arguments,
            } if self.definitions.type_def(*definition)?.builtin() == Some(BuiltinType::Array) => {
                arguments.first()?.clone()
            }
            TypeTerm::InlineArray { element, .. } | TypeTerm::Slice { element } => {
                (**element).clone()
            }
            _ => return None,
        };
        Some((element, mode))
    }

    fn check_numeric(
        &self,
        types: &TypeInterner,
        term: &TypeTerm,
        span: Span,
        admissible: NumericAdmission,
    ) -> Result<(), InferenceError> {
        if admissible == NumericAdmission::AtomicScalar {
            return match term {
                TypeTerm::Resolved(ty)
                    if matches!(types.get(*ty), Some(TypeKind::Integer(_) | TypeKind::Bool)) =>
                {
                    Ok(())
                }
                _ => Err(InferenceError::Contradiction {
                    span,
                    detail: "atomic operations require an integer or bool".to_owned(),
                }),
            };
        }
        let numeric = match term {
            TypeTerm::Resolved(ty) => matches!(
                types.get(*ty),
                Some(TypeKind::Integer(_)) | Some(TypeKind::Float(_))
            ),
            _ => false,
        };
        if numeric {
            if admissible == NumericAdmission::SignedOrFloat
                && matches!(term,
                TypeTerm::Resolved(ty) if matches!(types.get(*ty), Some(TypeKind::Integer(IntType::U8 | IntType::U16 | IntType::U32 | IntType::U64 | IntType::Usize))))
            {
                return Err(InferenceError::UnsignedNegation { span });
            }
            if admissible == NumericAdmission::IntegerOnly {
                let integer = match term {
                    TypeTerm::Resolved(ty) => matches!(types.get(*ty), Some(TypeKind::Integer(_))),
                    _ => false,
                };
                if !integer {
                    return Err(InferenceError::IntegerRequired {
                        span,
                        term: term.clone(),
                    });
                }
            }
            return Ok(());
        }

        if admissible == NumericAdmission::ScalarEquality {
            let boolean = matches!(
                term,
                TypeTerm::Resolved(ty) if matches!(types.get(*ty), Some(TypeKind::Bool))
            );
            if boolean {
                return Ok(());
            }
        }

        Err(InferenceError::NotNumeric {
            span,
            term: term.clone(),
        })
    }

    fn check_literal(
        &self,
        types: &TypeInterner,
        literal: &LiteralInfo,
        term: &TypeTerm,
        span: Span,
    ) -> Result<(), InferenceError> {
        let TypeTerm::Resolved(ty) = term else {
            return Err(InferenceError::LiteralOutOfRange {
                span,
                detail: format!("literal cannot have type {term}"),
            });
        };
        let Some(kind) = types.get(*ty) else {
            return Err(InferenceError::LiteralOutOfRange {
                span,
                detail: format!("literal cannot have unknown type {ty}"),
            });
        };

        match (literal.int, literal.float) {
            (Some(integer), None) => {
                let TypeKind::Integer(expected) = kind else {
                    return Err(InferenceError::LiteralOutOfRange {
                        span,
                        detail: format!("integer literal cannot have type {ty}"),
                    });
                };
                if integer_fits(*expected, integer.negative, integer.magnitude) {
                    Ok(())
                } else {
                    Err(InferenceError::LiteralOutOfRange {
                        span,
                        detail: format!(
                            "integer literal {}{} does not fit {}",
                            if integer.negative { "-" } else { "" },
                            integer.magnitude,
                            ty
                        ),
                    })
                }
            }
            (None, Some(float)) => {
                let TypeKind::Float(expected) = kind else {
                    return Err(InferenceError::LiteralOutOfRange {
                        span,
                        detail: format!("floating literal cannot have type {ty}"),
                    });
                };
                check_float_literal(*expected, float.value(), span)
            }
            (Some(_), Some(_)) => Err(InferenceError::LiteralOutOfRange {
                span,
                detail: "literal cannot be both an integer and a floating value".to_owned(),
            }),
            (None, None) => Err(InferenceError::LiteralOutOfRange {
                span,
                detail: "literal has no value".to_owned(),
            }),
        }
    }

    /// Fill unproduced components after the worklist has settled. Unrelated
    /// variables retain their ordinary type-inference requirements.
    fn apply_bottom_defaults(&mut self, types: &mut TypeInterner) -> Result<(), InferenceError> {
        let entries = std::mem::take(&mut self.bottom_defaults);
        if entries.is_empty() {
            return Ok(());
        }
        let never = types.never();
        let literal_roots = self
            .literal_vars
            .keys()
            .map(|variable| self.root(*variable))
            .collect::<BTreeSet<_>>();
        for (result, span, excluded) in entries {
            let excluded = excluded
                .into_iter()
                .map(|variable| self.root(variable))
                .collect::<BTreeSet<_>>();
            let mut variables = BTreeSet::new();
            self.collect_unbound_result_variables(&result, &mut variables);
            for variable in variables {
                if excluded.contains(&variable) || literal_roots.contains(&variable) {
                    continue;
                }
                self.bind_var(
                    variable,
                    TypeTerm::Resolved(never),
                    span,
                    ExpectedSource::Contextual,
                )?;
            }
        }
        Ok(())
    }

    fn collect_unbound_result_variables(
        &self,
        term: &TypeTerm,
        variables: &mut BTreeSet<TypeVarId>,
    ) {
        match term {
            TypeTerm::Var(variable) => {
                let root = self.root(*variable);
                match &self.vars[root.index()].binding {
                    Some(binding) => self.collect_unbound_result_variables(binding, variables),
                    None => {
                        variables.insert(root);
                    }
                }
            }
            TypeTerm::Tuple(elements) => {
                for element in elements {
                    self.collect_unbound_result_variables(element, variables);
                }
            }
            TypeTerm::InlineArray { element, .. } | TypeTerm::Slice { element } => {
                self.collect_unbound_result_variables(element, variables);
            }
            TypeTerm::Reference { target, .. } => {
                self.collect_unbound_result_variables(target, variables);
            }
            TypeTerm::Nominal { arguments, .. } => {
                for argument in arguments {
                    self.collect_unbound_result_variables(argument, variables);
                }
            }
            TypeTerm::Function {
                parameters, result, ..
            } => {
                for parameter in parameters {
                    self.collect_unbound_result_variables(parameter, variables);
                }
                self.collect_unbound_result_variables(result, variables);
            }
            TypeTerm::Closure { arguments, .. } | TypeTerm::GeneratorFrame { arguments, .. } => {
                for argument in arguments {
                    self.collect_unbound_result_variables(argument, variables);
                }
            }
            TypeTerm::Resolved(_) | TypeTerm::Parameter(_) | TypeTerm::Internal(_) => {}
        }
    }

    fn apply_defaults(&mut self, types: &mut TypeInterner) -> Result<bool, InferenceError> {
        // Choose the container shape before defaulting its element. Sibling
        // literals can then constrain each other's element variables.
        if let Some(array) = self.definitions.prelude_type_ids().map(|ids| ids.array) {
            let mut selected = false;
            for constraint in self.pending.clone() {
                if let Constraint::ArrayLiteral {
                    element,
                    length,
                    result,
                    span,
                } = constraint
                {
                    if length > 0 {
                        if let TypeTerm::Var(var) = self.resolve_term(&result) {
                            self.bind_var(
                                var,
                                TypeTerm::Nominal {
                                    definition: array,
                                    arguments: vec![element],
                                },
                                span,
                                ExpectedSource::Contextual,
                            )?;
                            selected = true;
                        }
                    }
                }
            }
            if selected {
                return Ok(true);
            }
        }
        let mut changed = false;
        let integer_default = types.i64();
        let float_default = types.f64();
        let mut applied: BTreeMap<TypeVarId, LiteralVarKind> = BTreeMap::new();

        let literals = self
            .literal_vars
            .iter()
            .map(|(variable, kind)| (*variable, *kind))
            .collect::<Vec<_>>();
        for (variable, kind) in literals {
            let root = self.find(variable);
            if self.vars[root.index()].binding.is_some() {
                continue;
            }
            if let Some(previous) = applied.get(&root) {
                if *previous != kind {
                    let span = self.vars[root.index()].span;
                    return Err(InferenceError::Contradiction {
                        span,
                        detail: "literal is required to be both an integer and a float".to_owned(),
                    });
                }
                continue;
            }
            let span = self.vars[root.index()].span;
            let default = match kind {
                LiteralVarKind::Integer => integer_default,
                LiteralVarKind::Float => float_default,
            };
            self.bind_var(
                root,
                TypeTerm::Resolved(default),
                span,
                ExpectedSource::Literal,
            )?;
            applied.insert(root, kind);
            changed = true;
        }

        let pending = std::mem::take(&mut self.pending);
        let mut remaining = VecDeque::new();
        for constraint in pending {
            match constraint {
                Constraint::DefaultIfUnconstrained { var, default, span } => {
                    let root = self.find(var);
                    if self.vars[root.index()].binding.is_none() {
                        self.bind_var(
                            root,
                            TypeTerm::Resolved(default),
                            span,
                            ExpectedSource::Contextual,
                        )?;
                        changed = true;
                    }
                }
                other => remaining.push_back(other),
            }
        }
        self.pending = remaining;
        Ok(changed)
    }

    fn missing_from_pending(&mut self) -> InferenceError {
        let mut entries = Vec::new();
        for constraint in &self.pending {
            for variable in constraint.variables() {
                let root = self.root(variable);
                if self.vars[root.index()].binding.is_none() {
                    entries.push((self.vars[root.index()].span, root));
                }
            }
        }
        entries.sort();
        entries.dedup();
        if entries.is_empty() {
            let span = self
                .pending
                .front()
                .map(Constraint::span)
                .unwrap_or_else(Span::synthetic);
            return InferenceError::Contradiction {
                span,
                detail: "type inference made no progress".to_owned(),
            };
        }
        let variables = entries
            .iter()
            .map(|(_, variable)| *variable)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        let spans = entries
            .iter()
            .map(|(span, _)| *span)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        let span = spans.first().copied().unwrap_or_else(Span::synthetic);
        let related = spans.into_iter().skip(1).collect();
        InferenceError::MissingTypeInfo {
            span,
            variables,
            related,
        }
    }

    fn make_incomplete(&self, reason: IncompleteReason, span: Span) -> InferenceIncomplete {
        InferenceIncomplete {
            reason,
            max_constraints: self.limits.max_constraints,
            max_iterations: self.limits.max_iterations,
            constraints: self.scheduled,
            iterations: self.iterations,
            span,
        }
    }

    fn build_substitution(
        &mut self,
        types: &mut TypeInterner,
    ) -> Result<BTreeMap<TypeVarId, TypeId>, InferenceError> {
        let mut substitution = BTreeMap::new();
        for index in 0..self.vars.len() {
            let raw = u32::try_from(index).expect("type variable table exhausted");
            let variable = TypeVarId::from_u32(raw);
            let root = self.find(variable);
            let Some(binding) = self.vars[root.index()].binding.clone() else {
                continue;
            };
            let ty = self.materialize(&binding, types)?;
            substitution.insert(variable, ty);
        }
        Ok(substitution)
    }

    /// Best-effort substitution for an inference run that already failed.
    ///
    /// Variables whose bindings cannot be fully materialized are omitted
    /// rather than failing the whole map, so unrelated locals keep their
    /// concrete types during finalization.
    fn build_substitution_partial(
        &mut self,
        types: &mut TypeInterner,
    ) -> BTreeMap<TypeVarId, TypeId> {
        let mut substitution = BTreeMap::new();
        for index in 0..self.vars.len() {
            let raw = u32::try_from(index).expect("type variable table exhausted");
            let variable = TypeVarId::from_u32(raw);
            let root = self.find(variable);
            let Some(binding) = self.vars[root.index()].binding.clone() else {
                continue;
            };
            if let Ok(ty) = self.materialize(&binding, types) {
                substitution.insert(variable, ty);
            }
        }
        substitution
    }
}

fn substitute_parameters(
    term: &TypeTerm,
    substitution: &BTreeMap<GenericParamId, TypeTerm>,
) -> TypeTerm {
    match term {
        TypeTerm::Parameter(parameter) => substitution
            .get(parameter)
            .cloned()
            .unwrap_or(TypeTerm::Parameter(*parameter)),
        TypeTerm::Tuple(elements) => TypeTerm::Tuple(
            elements
                .iter()
                .map(|element| substitute_parameters(element, substitution))
                .collect(),
        ),
        TypeTerm::InlineArray { element, length } => TypeTerm::InlineArray {
            element: Box::new(substitute_parameters(element, substitution)),
            length: *length,
        },
        TypeTerm::Slice { element } => TypeTerm::Slice {
            element: Box::new(substitute_parameters(element, substitution)),
        },
        TypeTerm::Reference { mode, target } => TypeTerm::Reference {
            mode: *mode,
            target: Box::new(substitute_parameters(target, substitution)),
        },
        TypeTerm::Nominal {
            definition,
            arguments,
        } => TypeTerm::Nominal {
            definition: *definition,
            arguments: arguments
                .iter()
                .map(|argument| substitute_parameters(argument, substitution))
                .collect(),
        },
        TypeTerm::Function {
            parameters,
            vacancies,
            result,
        } => TypeTerm::Function {
            parameters: parameters
                .iter()
                .map(|parameter| substitute_parameters(parameter, substitution))
                .collect(),
            vacancies: vacancies.clone(),
            result: Box::new(substitute_parameters(result, substitution)),
        },
        TypeTerm::Closure {
            body,
            arguments,
            vacancies,
        } => TypeTerm::Closure {
            body: *body,
            arguments: arguments
                .iter()
                .map(|argument| substitute_parameters(argument, substitution))
                .collect(),
            vacancies: vacancies.clone(),
        },
        TypeTerm::GeneratorFrame { body, arguments } => TypeTerm::GeneratorFrame {
            body: *body,
            arguments: arguments
                .iter()
                .map(|argument| substitute_parameters(argument, substitution))
                .collect(),
        },
        TypeTerm::Var(_) | TypeTerm::Resolved(_) | TypeTerm::Internal(_) => term.clone(),
    }
}

fn copy_detail(term: &TypeTerm) -> String {
    if matches!(term, TypeTerm::Parameter(_)) {
        "an unconstrained generic parameter is not implicitly copyable".to_owned()
    } else {
        "owned allocations, exclusive references, closures, and generator frames are not implicitly copyable".to_owned()
    }
}

fn integer_fits(kind: IntType, negative: bool, magnitude: u128) -> bool {
    let (width, signed) = match kind {
        IntType::I8 => (8u32, true),
        IntType::I16 => (16, true),
        IntType::I32 => (32, true),
        IntType::I64 => (64, true),
        IntType::U8 => (8, false),
        IntType::U16 => (16, false),
        IntType::U32 => (32, false),
        IntType::U64 => (64, false),
        IntType::Usize => (64, false),
    };
    if signed {
        if negative {
            magnitude <= 1u128 << (width - 1)
        } else {
            magnitude < 1u128 << (width - 1)
        }
    } else if negative {
        magnitude == 0
    } else {
        magnitude < 1u128 << width
    }
}

fn check_float_literal(kind: FloatType, value: f64, span: Span) -> Result<(), InferenceError> {
    let (name, finite) = match kind {
        FloatType::F32 => ("f32", (value as f32).is_finite()),
        FloatType::F64 => ("f64", value.is_finite()),
    };
    if finite {
        Ok(())
    } else {
        Err(InferenceError::LiteralOutOfRange {
            span,
            detail: format!("floating literal {value} does not fit {name}"),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn speculative_solves_can_spend_the_exact_budget() {
        let definitions = Definitions::new();
        let mut types = TypeInterner::new();
        let mut inference = TypeInference::new(&definitions, &types);
        // This body has only the primitive types in its snapshot.
        inference.remaining_probe_work = types.len();
        assert!(inference.solved_snapshot(&mut types).is_some());
        assert_eq!(inference.remaining_probe_work, 0);
        assert_eq!(inference.probe_limit_span, None);
        assert!(inference.solved_snapshot(&mut types).is_none());
        assert_eq!(inference.probe_limit_span, Some(Span::synthetic()));
    }
}
