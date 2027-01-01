//! Typed calls to SomeLang.Compiler.Bridge. Lean owns the implementation
//! of each constructor, including the tags of nullary alternatives.

use crate::mir::{AssumptionKind, BinaryOp, CleanupReason, UnaryOp};
use crate::types::{FloatType, IntType, RefMode};
use std::ffi::c_void;
use std::marker::PhantomData;
use std::mem;
use std::ptr::NonNull;

type Raw = NonNull<c_void>;

/// One Lean reference. Calls consume arguments by value. If construction
/// fails, Rust drops partial results on this same Lean thread.
#[repr(transparent)]
pub struct Owned<T>(Raw, PhantomData<T>);

impl<T> Owned<T> {
    pub fn share(&self) -> Self {
        Self(unsafe { sl_retain(self.0) }, PhantomData)
    }

    fn into_raw(self) -> Raw {
        let raw = self.0;
        mem::forget(self);
        raw
    }
}

impl<T> Drop for Owned<T> {
    fn drop(&mut self) {
        unsafe { sl_release(self.0) }
    }
}

pub enum Nat {}
pub enum Ty {}
pub enum NumTy {}
pub enum Place {}
pub enum Projection {}
pub enum Fields {}
pub enum Layout {}
pub enum Value {}
pub enum Operand {}
pub enum Target {}
pub enum Tags {}
pub enum Resource {}
pub enum FfiScalar {}
pub enum FfiSignature {}
pub enum External {}
pub enum FfiParam {}
pub enum Image {}
pub enum Assumption {}
pub enum Op {}
pub enum Term {}
pub enum Local {}
pub enum Block {}
pub enum Body {}
pub enum Location {}
pub enum BodyInfo {}
pub enum LayoutInfo {}
pub enum VariantName {}
pub enum Binding {}
pub enum Marker {}
pub enum NamedOp {}
pub enum LawArg {}
pub enum LawApp {}
pub enum Family {}
pub enum ImportArtifact {}
pub enum Session {}
pub enum FailureSite {}
pub enum Templates {}
pub struct IoResult<T>(PhantomData<T>);

pub type List<T> = Owned<Vec<T>>;

extern "C" {
    fn sl_release(value: Raw);
    fn sl_retain(value: Raw) -> Raw;
    fn sl_nil() -> Raw;
    fn sl_cons(head: Raw, tail: Raw) -> Raw;
    fn sl_string(ptr: *const u8, len: usize) -> Owned<String>;
    fn sl_is_ok(value: Raw) -> u8;
    fn sl_result(value: Raw) -> Raw;
    fn sl_error_text(value: Raw) -> Owned<String>;
    fn sl_string_data(value: Raw) -> *const u8;
    fn sl_string_len(value: Raw) -> usize;
    fn sl_initialize() -> Owned<IoResult<()>>;
    fn sl_path(sysroot: Owned<String>, modules: Owned<String>) -> Owned<IoResult<()>>;
    fn sl_thread_enter();
    fn sl_thread_exit();
}

pub fn string(s: &str) -> Owned<String> {
    unsafe { sl_string(s.as_ptr(), s.len()) }
}

pub fn list<T>(items: impl DoubleEndedIterator<Item = Owned<T>>) -> List<T> {
    let nil = Owned(unsafe { sl_nil() }, PhantomData);
    items.rfold(nil, |tail, head| {
        Owned(
            unsafe { sl_cons(head.into_raw(), tail.into_raw()) },
            PhantomData,
        )
    })
}

impl<T> Owned<IoResult<T>> {
    pub fn result(self) -> Result<Owned<T>, String> {
        let ok = unsafe { sl_is_ok(self.0) != 0 };
        let value = unsafe { sl_result(self.into_raw()) };
        if ok {
            Ok(Owned(value, PhantomData))
        } else {
            Err(unsafe { sl_error_text(value) }.text())
        }
    }
}

impl Owned<String> {
    pub fn text(&self) -> String {
        let bytes =
            unsafe { std::slice::from_raw_parts(sl_string_data(self.0), sl_string_len(self.0)) };
        String::from_utf8_lossy(bytes).into_owned()
    }
}

// Initialize Lean once for the process and attach each foreign caller thread.
// The guard owns thread-local Lean resources until the thread exits.
struct Thread;
impl Drop for Thread {
    fn drop(&mut self) {
        unsafe { sl_thread_exit() }
    }
}

thread_local! {
    static ATTACHED: Result<Thread, String> = attach();
}

fn attach() -> Result<Thread, String> {
    use std::sync::OnceLock;
    static INITIAL: OnceLock<Result<(), String>> = OnceLock::new();
    let mut first = false;
    INITIAL
        .get_or_init(|| {
            first = true;
            unsafe { sl_initialize() }.result()?;
            unsafe {
                sl_path(
                    string(env!("SOME_LEAN_SYSROOT")),
                    string(env!("SOME_LEAN_MODULES")),
                )
            }
            .result()?;
            Ok(())
        })
        .clone()?;
    if !first {
        unsafe { sl_thread_enter() };
    }
    Ok(Thread)
}

pub fn initialize() -> Result<(), String> {
    ATTACHED.with(|t| t.as_ref().map(|_| ()).map_err(Clone::clone))
}

// Each symbol names a constructor in Bridge.lean. An owned argument is
// transferred exactly once. A global constant needs a new reference.
macro_rules! constructors {
    ($($name:ident ($($arg:ident: $ty:ty),*) -> $result:ty;)*) => {$(
        #[allow(clippy::too_many_arguments, reason = "Each wrapper matches one fixed Lean C signature")]
        pub fn $name($($arg: $ty),*) -> Owned<$result> {
            extern "C" {
                #[link_name = concat!("sl_", stringify!($name))]
                fn construct($($arg: $ty),*) -> Owned<$result>;
            }
            unsafe { construct($($arg),*) }
        }
    )*};
}

macro_rules! constants {
    ($($name:ident : $result:ty;)*) => {$(
        pub fn $name() -> Owned<$result> {
            extern "C" {
                #[link_name = concat!("sl_", stringify!($name))]
                static VALUE: Raw;
            }
            Owned(unsafe { sl_retain(VALUE) }, PhantomData)
        }
    )*};
}

// Lean exports small enumerations as bytes. Read the named values after
// module initialization instead of mirroring discriminants from either side.
#[repr(transparent)]
pub struct Tag<T>(u8, PhantomData<T>);

macro_rules! tag {
    ($prefix:literal, $name:ident) => {{
        extern "C" {
            #[link_name = concat!("sl_", $prefix, "_", stringify!($name))]
            static VALUE: u8;
        }
        Tag(unsafe { VALUE }, PhantomData)
    }};
}

macro_rules! enumeration {
    ($prefix:literal, $ty:ident { $($variant:ident),* }) => {
        impl From<$ty> for Tag<$ty> {
            fn from(value: $ty) -> Self {
                match value {
                    $($ty::$variant => tag!($prefix, $variant)),*
                }
            }
        }
    };
}

enumeration!("float", FloatType { F32, F64 });
enumeration!("mode", RefMode { Shared, Exclusive });
enumeration!(
    "assumption",
    AssumptionKind {
        Disjoint,
        Target,
        Initialized
    }
);
enumeration!(
    "int",
    IntType {
        I8,
        I16,
        I32,
        I64,
        U8,
        U16,
        U32,
        U64,
        Usize
    }
);
enumeration!(
    "unary",
    UnaryOp {
        Not,
        BitNot,
        Neg,
        Plus
    }
);
enumeration!(
    "binary",
    BinaryOp {
        Add,
        Sub,
        Mul,
        Div,
        Remainder,
        BitAnd,
        BitXor,
        BitOr,
        Shl,
        Shr,
        Eq,
        Ne,
        Lt,
        Le,
        Gt,
        Ge
    }
);
enumeration!(
    "reason",
    CleanupReason {
        ScopeExit,
        AssignmentOverwrite,
        ExplicitDrop,
        Break,
        Continue,
        Return,
        ErrorReturn,
        Temporary,
        LastUse
    }
);

constants! {
    task_group: Resource;
    type_only: Resource;
    foreign_handle: Resource;
    ffi_unit: FfiScalar;
    ffi_bool: FfiScalar;
    ffi_handle: FfiScalar;
    complete_generator: Term;
    join: Target;
    projection_deref: Projection;
    no_tag: Option<Nat>;
    fields_nil: Fields;
    type_bool: Ty;
    type_unit: Ty;
    type_never: Ty;
    value_unit: Value;
    ret: Term;
    abort: Term;
    unreachable: Term;
}

constructors! {
    ffi_int(ty: Tag<IntType>) -> FfiScalar;
    ffi_float(ty: Tag<FloatType>) -> FfiScalar;
    ffi_field(name: Owned<String>, ty: Owned<FfiScalar>) -> (String, FfiScalar);
    ffi_record(name: Owned<String>, fields: List<(String, FfiScalar)>) -> FfiScalar;
    ffi_array(element: Owned<FfiScalar>, length: Owned<Nat>) -> FfiScalar;
    ffi_ref(writable: u8, target: Owned<FfiScalar>) -> FfiParam;
    ffi_slice(writable: u8, element: Owned<FfiScalar>) -> FfiParam;
    ffi_value(ty: Owned<FfiScalar>) -> FfiParam;
    ffi_bytes(writable: u8) -> FfiParam;
    ffi_callback(args: List<FfiScalar>, result: Owned<FfiScalar>) -> FfiParam;
    ffi_targets(slot: Owned<Nat>, targets: List<Nat>) -> (Nat, Vec<Nat>);
    ffi_signature(params: List<FfiParam>, result: Owned<FfiScalar>) -> FfiSignature;
    ffi_decl(symbol: Owned<String>, name: Owned<String>, signature: Owned<FfiSignature>, declared: u8) -> External;
    ffi_templates(session: Owned<Session>, declarations: List<External>, listing: u8) -> IoResult<String>;
    ffi_body(symbol: Owned<String>, signature: Owned<FfiSignature>, callbacks: List<(Nat, Vec<Nat>)>, args: List<Ty>, ret: Owned<Ty>) -> Body;
    imports(text: Owned<String>) -> IoResult<String>;
    law_exports(modules: List<String>, artifacts: List<ImportArtifact>) -> IoResult<String>;
    marker_goal(body: Owned<Nat>, site: Owned<Nat>, name: Owned<String>, reach: u8) -> Marker;
    site_laws(marker: Owned<Marker>, givens: List<LawApp>) -> Marker;
    law_site(name: Owned<String>, atoms: List<LawApp>) -> Marker;
    named_op(name: Owned<String>, body: Owned<Nat>) -> NamedOp;
    law_type(ty: Owned<Ty>, ops: List<NamedOp>) -> LawArg;
    law_operation(body: Owned<Nat>) -> LawArg;
    law_callback(layout: Owned<Nat>, tag: Owned<Nat>, body: Owned<Nat>, name: Owned<String>) -> LawArg;
    law_app(module: Owned<String>, name: Owned<String>, args: List<LawArg>) -> LawApp;
    family(types: List<Nat>, operations: List<Nat>) -> Family;
    family_callback(f: Owned<Family>, layout: Owned<Nat>, tag: Owned<Nat>, body: Owned<Nat>) -> Family;
    fixed_parameters(binding: Owned<Binding>, fixed: Owned<String>) -> Binding;
    select_callback(binding: Owned<Binding>, position: Owned<Nat>, tag: Owned<Nat>) -> Binding;
    family_binding(binding: Owned<Binding>, family: Owned<Family>) -> Binding;
    require_site(body: Owned<Nat>, site: Owned<Nat>) -> Marker;
    runtime_binding(name: Owned<String>, image: Owned<Image>, sites: List<Marker>, body: Owned<Nat>, independent: u8) -> Binding;
    import_artifact(module: Owned<String>, path: Owned<String>, automatic: u8) -> ImportArtifact;
    first_goal(binding: Owned<Binding>) -> String;
    certificate_key(bindings: List<Binding>) -> String;
    failure_site() -> IoResult<FailureSite>;
    failed_goal(site: Owned<FailureSite>) -> IoResult<Nat>;
    start_file(path: Owned<String>, text: Owned<String>, module: Owned<String>, bindings: List<Binding>, artifacts: List<ImportArtifact>, certificate: Owned<String>, failure: Owned<FailureSite>) -> IoResult<Session>;
    start_templates(path: Owned<String>, text: Owned<String>, module: Owned<String>, bindings: List<Binding>, artifacts: List<ImportArtifact>, certificate: Owned<String>) -> IoResult<Session>;
    source_note(location: Owned<String>, source: Owned<String>) -> (String, String);
    templates(session: Owned<Session>, notes: List<(String, String)>, listing: u8, write: u8) -> IoResult<Templates>;
    template_text(templates: Owned<Templates>) -> String;
    template_notices(templates: Owned<Templates>) -> String;
    request_file(file: Owned<Session>) -> String;
    request_entry(file: Owned<Session>) -> String;
    request_selector(file: Owned<Session>) -> String;
    bind_file(file: Owned<Session>, image: Owned<Image>) -> IoResult<Session>;
    finish_file(file: Owned<Session>, output: Owned<String>, certificate: Owned<String>) -> IoResult<String>;
    nat(n: usize) -> Nat;
    proof_start(site: Owned<Nat>) -> Op;
    proof_assert(site: Owned<Nat>, condition: Owned<Operand>) -> Op;
    interpret(data: Owned<Image>, fuel: u64) -> Report;
    report_message(report: Owned<Report>) -> String;
    text_arguments(args: List<String>) -> Arguments;
    report(result: Owned<Comparison>) -> IoResult<String>;
    type_int(ty: Tag<IntType>) -> Ty;
    type_float(ty: Tag<FloatType>) -> Ty;
    num_int(ty: Tag<IntType>) -> NumTy;
    num_float(ty: Tag<FloatType>) -> NumTy;
    value_float(ty: Tag<FloatType>, bits: u64) -> Value;
    value_int(ty: Tag<IntType>, bits: u64) -> Value;
    value_bool(value: u8) -> Value;
    operand_local(slot: Owned<Nat>) -> Operand;
    operand_constant(value: Owned<Value>) -> Operand;
    type_ref(mode: Tag<RefMode>, target: Owned<Ty>, slice: u8) -> Ty;
    type_array(element: Owned<Ty>) -> Ty;
    type_box(payload: Owned<Ty>) -> Ty;
    frozen_slice(element: Owned<Ty>, fields: Owned<Fields>) -> Value;
    projection_slice(start: Owned<Option<Nat>>, end: Owned<Option<Nat>>) -> Projection;
    borrow(mode: Tag<RefMode>, src: Owned<Place>, dst: Owned<Place>) -> Op;
    assumption(kind: Tag<AssumptionKind>, anchors: List<Nat>) -> Assumption;
    assumed_borrow(claims: List<Assumption>, mode: Tag<RefMode>, src: Owned<Place>, dst: Owned<Place>) -> Op;
    assumed_read(claims: List<Assumption>, take: u8, src: Owned<Place>, dst: Owned<Place>) -> Op;
    type_aggregate(layout: Owned<Nat>) -> Ty;
    layout_array(element: Owned<Ty>, length: Owned<Nat>) -> Layout;
    layout_tuple(fields: List<Ty>) -> Layout;
    layout_callable(environments: List<Vec<Ty>>) -> Layout;
    layout_record(definition: Owned<Nat>, fields: List<(Nat,Ty)>) -> Layout;
    layout_enum(definition: Owned<Nat>, variants: List<(Nat,Vec<Ty>)>) -> Layout;
    field_decl(id: Owned<Nat>, ty: Owned<Ty>) -> (Nat,Ty);
    variant_decl(id: Owned<Nat>, fields: List<Ty>) -> (Nat,Vec<Ty>);
    projection_index(slot: Owned<Nat>) -> Projection;
    projection_cursor(slot: Owned<Nat>) -> Projection;
    projection_field(id: Owned<Nat>) -> Projection;
    projection_tuple(i: Owned<Nat>) -> Projection;
    projection_variant(tag: Owned<Nat>, i: Owned<Nat>) -> Projection;
    place(base: Owned<Nat>, path: List<Projection>) -> Place;
    tag(id: Owned<Nat>) -> Option<Nat>;
    fields_present(value: Owned<Value>,tail: Owned<Fields>) -> Fields;
    construct(tag: Owned<Option<Nat>>, fields: List<Operand>, dst: Owned<Place>) -> Op;
    switch_tag(value: Owned<Place>, targets: List<(Nat,Nat)>) -> Term;
    target(tag: Owned<Nat>, block: Owned<Nat>) -> (Nat,Nat);
    storage_live(slot: Owned<Nat>) -> Op;
    storage_dead(slot: Owned<Nat>) -> Op;
    check_place(slot: Owned<Place>) -> Op;
    constant(value: Owned<Value>, dst: Owned<Place>) -> Op;
    copy(src: Owned<Place>, dst: Owned<Place>) -> Op;
    move_value(src: Owned<Place>, dst: Owned<Place>) -> Op;
    unary(op: Tag<UnaryOp>, arg: Owned<Operand>, dst: Owned<Place>) -> Op;
    binary(op: Tag<BinaryOp>, x: Owned<Operand>, y: Owned<Operand>, dst: Owned<Place>) -> Op;
    convert(arg: Owned<Operand>, ty: Owned<NumTy>, dst: Owned<Place>) -> Op;
    store(dst: Owned<Nat>, arg: Owned<Operand>) -> Op;
    drop_value(slot: Owned<Place>, reason: Tag<CleanupReason>) -> Op;
    cleanup(roots: List<Nat>, reason: Tag<CleanupReason>) -> Op;
    goto_block(block: Owned<Nat>) -> Term;
    branch(cond: Owned<Operand>, yes: Owned<Nat>, no: Owned<Nat>) -> Term;
    call(target: Owned<Target>, args: List<Operand>, dst: Owned<Nat>, next: Owned<Nat>) -> Term;
    direct(body: Owned<Nat>) -> Target;
    invoke(callee: Owned<Place>, targets: List<Nat>) -> Target;
    intrinsic(kind: Tag<crate::runtime::IntrinsicKind>) -> Target;
    generator_constructor(body: Owned<Nat>) -> Target;
    generator_resume(place: Owned<Place>) -> Target;
    spawn(targets: List<Nat>) -> Target;
    spawn_in(targets: List<Nat>) -> Target;
    suspend(yielded: Owned<Operand>, next: Owned<Nat>, active: List<Nat>) -> Term;
    generator(body: Owned<Nat>) -> Resource;
    matrix(ty: Owned<Ty>) -> Resource;
    row_view(ty: Owned<Ty>) -> Resource;
    task(ty: Owned<Ty>) -> Resource;
    atomic(ty: Owned<Ty>) -> Resource;
    shared(ty: Owned<Ty>) -> Resource;
    claim(ty: Owned<Ty>) -> Resource;
    destructor(ty: Owned<Ty>, body: Owned<Nat>) -> (Ty, Nat);
    resource(layout: Owned<Nat>, handle: Owned<Resource>) -> (Nat, Resource);
    tags(some: Owned<Nat>, none: Owned<Nat>, ok: Owned<Nat>, err: Owned<Nat>,
        invalid: Owned<Nat>, source: Owned<Nat>, mismatch: Owned<Nat>, coverage: Owned<Nat>) -> Tags;
    parameter(ty: Owned<Ty>) -> Local;
    vacant_parameter(ty: Owned<Ty>, err: Owned<Nat>) -> Local;
    binding_local(ty: Owned<Ty>) -> Local;
    temporary(ty: Owned<Ty>) -> Local;
    return_local(ty: Owned<Ty>) -> Local;
    block(ops: List<Op>, term: Owned<Term>) -> Block;
    body(locals: List<Local>, entry: Owned<Nat>, result: Owned<Nat>, blocks: List<Block>) -> Body;
    location(file: Owned<String>, line: Owned<Nat>, column: Owned<Nat>) -> Location;
    binding(name: Owned<String>, slot: Owned<Nat>) -> (String,Nat);
    body_info(name: Owned<String>, locals: List<Location>, bindings: List<(String,Nat)>, points: List<Vec<Location>>, headers: List<Nat>) -> BodyInfo;
    variant_name(owner: Owned<String>, member: Owned<String>, tag: Owned<Nat>) -> VariantName;
    layout_info(name: Owned<String>, description: Owned<String>, fields: List<String>) -> LayoutInfo;
    capture(bodies: List<Body>, infos: List<BodyInfo>, layouts: List<Layout>, names: List<LayoutInfo>, variants: List<VariantName>,
        destructors: List<(Ty,Nat)>, resources: List<(Nat,Resource)>, tags: Owned<Tags>) -> Image;
}

#[cfg(test)]
constructors! {
    value_array(element: Owned<Ty>, capacity: Owned<Nat>, fields: Owned<Fields>) -> Value;
    value_box(payload: Owned<Ty>, fields: Owned<Fields>) -> Value;
    value_aggregate(layout: Owned<Nat>, tag: Owned<Option<Nat>>, fields: Owned<Fields>) -> Value;
    fields_vacant(tail: Owned<Fields>) -> Fields;
    value_arguments(args: List<Value>) -> Arguments;
    unique(value: Owned<Value>) -> Value;
    unique_slice(element: Owned<Ty>, fields: Owned<Fields>) -> Value;
}

use crate::runtime::{AbortReasonKind, IntrinsicKind};

/// Call targets such as spawn have their own MIR representation. Foreign
/// analysis and source expansion have no implementation in this machine.
pub fn builtin(kind: IntrinsicKind) -> Result<Tag<IntrinsicKind>, String> {
    macro_rules! match_kind {
        ($($name:ident),*) => {
            match kind {
                $(IntrinsicKind::$name => Ok(tag!("builtin", $name)),)*
                IntrinsicKind::Spawn | IntrinsicKind::SpawnIn | IntrinsicKind::Join
                | IntrinsicKind::MemReplace => Err(format!("intrinsic {kind:?} must be lowered before capture")),
                IntrinsicKind::ModelUnknown | IntrinsicKind::HostExchange
                | IntrinsicKind::Other => Err(format!("intrinsic {kind:?} requires external services")),
            }
        }
    }
    match_kind!(
        FfiIsNull,
        Array,
        Len,
        Push,
        AppendBytes,
        Remove,
        Clear,
        Boxed,
        Unbox,
        MatrixFromValues,
        MatrixRows,
        RowCount,
        ColumnCount,
        SplitRows,
        TakeRow,
        AppendRows,
        TryRowLayout,
        ElementMut,
        RecombineRows,
        BitCast,
        ParseI64,
        Abort,
        SplitAt,
        RecombineSlices,
        Strided,
        StridedMut,
        StridedLen,
        StridedStride,
        StridedSelect,
        StridedSelectMut,
        StridedSlice,
        StridedSliceMut,
        SplitStrided,
        LanesMut,
        LaneCount,
        SplitLane,
        AtomicNew,
        AtomicLoad,
        AtomicStore,
        AtomicExchange,
        AtomicCompareExchange,
        AtomicFetchAdd,
        AtomicFetchSub,
        TaskGroupNew,
        TaskGroupWait,
        RequestCancel,
        CancelRequested,
        SharedNew,
        SharedRetain,
        SharedTryClaim,
        ClaimMut,
        SharedPublish,
        SharedRelease
    )
}

pub enum Cell {}
pub enum Frame {}
pub enum Snapshot {}
pub enum Arguments {}
pub enum Cursor {}
pub enum ValueArray {}
pub enum Comparison {}

enumeration!(
    "abort",
    AbortReasonKind {
        SourceAbort,
        ProofAssertion,
        ArithmeticOverflow,
        DivisionByZero,
        InvalidShift,
        ConversionFailure,
        BoundsFailure,
        AllocationFailure
    }
);

constants! {
    dead: Cell;
    vacant: Cell;
    generator_cell: Cell;
    task_cell: Cell;
    task_group_cell: Cell;
    atomic_cell: Cell;
    shared_cell: Cell;
    claim_cell: Cell;
    matrix_cell: Cell;
    row_view_cell: Cell;
}

extern "C" {
    fn sl_goal_index(index: Owned<Nat>) -> usize;
    fn sl_same_obligation(a: Owned<Binding>, b: Owned<Binding>) -> u8;
    fn sl_ready(cursor: Owned<Cursor>) -> u8;
    fn sl_input_size(values: Owned<ValueArray>) -> usize;
    fn sl_input_at(values: Owned<ValueArray>, index: usize) -> Owned<Value>;
    fn sl_input_bits(value: Owned<Value>) -> u64;
    fn sl_input_tag(value: Owned<Value>) -> u32;
    fn sl_input_capacity(value: Owned<Value>) -> u64;
}

impl Owned<FailureSite> {
    pub fn index(&self) -> Option<usize> {
        let index = failed_goal(self.share()).result().ok()?;
        // Zero denotes a failure outside any source obligation.
        unsafe { sl_goal_index(index) }.checked_sub(1)
    }
}

impl Owned<Binding> {
    pub fn same_obligation(&self, other: &Self) -> bool {
        unsafe { sl_same_obligation(self.share(), other.share()) != 0 }
    }
}

impl Owned<Cursor> {
    pub fn ready(&self) -> bool {
        unsafe { sl_ready(self.share()) != 0 }
    }
}

impl Owned<ValueArray> {
    pub fn values(&self) -> impl ExactSizeIterator<Item = Owned<Value>> + '_ {
        let n = unsafe { sl_input_size(self.share()) };
        (0..n).map(move |i| unsafe { sl_input_at(self.share(), i) })
    }
}

impl Owned<Value> {
    pub fn bits(self) -> u64 {
        unsafe { sl_input_bits(self) }
    }

    pub fn variant(&self) -> u32 {
        unsafe { sl_input_tag(self.share()) }
    }

    pub fn capacity(&self) -> u64 {
        unsafe { sl_input_capacity(self.share()) }
    }
}

constructors! {
    scalar_cell(value: Owned<Value>) -> Cell;
    aggregate_cell(layout: Owned<Nat>, tag: Owned<Option<Nat>>, fields: List<Nat>) -> Cell;
    array_cell(element: Owned<Ty>, capacity: Owned<Nat>, fields: List<Nat>) -> Cell;
    box_cell(element: Owned<Ty>, payload: Owned<Nat>) -> Cell;
    reference_cell(mode: Tag<RefMode>, target: Owned<Nat>) -> Cell;
    slice_cell(mode: Tag<RefMode>, element: Owned<Ty>, start: Owned<Nat>, stride: Owned<Nat>, lanes: Owned<Option<Nat>>, fields: List<Nat>) -> Cell;
    buffer_cell(element: Owned<Ty>, fields: List<Nat>) -> Cell;
    pointer_cell(bits: u64) -> Cell;
    frame(body: Owned<Nat>, block: Owned<Nat>, op: Owned<Nat>, locals: List<Nat>) -> Frame;
    continuation(frame: Owned<Frame>, dst: Owned<Nat>, next: Owned<Nat>) -> Frame;
    running(stack: List<Frame>, updates: List<Cell>, cells: List<Cell>) -> Snapshot;
    aborted(body: Owned<Nat>, block: Owned<Nat>, op: Owned<Nat>, why: Tag<AbortReasonKind>) -> Snapshot;
    false_assumption(body: Owned<Nat>, block: Owned<Nat>, op: Owned<Nat>, kind: Tag<AssumptionKind>) -> Snapshot;
    normal_exit(value: Owned<Cell>, updates: List<Cell>, cells: List<Cell>) -> Snapshot;
    begin_compare(image: Owned<Image>, args: Owned<Arguments>) -> Cursor;
    inputs(cursor: Owned<Cursor>) -> ValueArray;
    input_fields(value: Owned<Value>) -> ValueArray;
    current(cursor: Owned<Cursor>) -> Comparison;
    compare_step(cursor: Owned<Cursor>, rust: Owned<Snapshot>) -> Cursor;
    compare_result(cursor: Owned<Cursor>, rust: Owned<Snapshot>) -> Comparison;
}

pub enum Report {}

impl Owned<Report> {
    pub fn failed_assumption(&self, kind: AssumptionKind) -> bool {
        extern "C" {
            fn sl_report_failed_assumption(report: Owned<Report>, kind: Tag<AssumptionKind>) -> u8;
        }
        unsafe { sl_report_failed_assumption(self.share(), kind.into()) != 0 }
    }

    pub fn code(&self) -> u8 {
        extern "C" {
            fn sl_report_code(report: Owned<Report>) -> u8;
        }
        unsafe { sl_report_code(self.share()) }
    }

    pub fn point(&self) -> (usize, usize, usize) {
        extern "C" {
            fn sl_report_body(report: Owned<Report>) -> usize;
            fn sl_report_block(report: Owned<Report>) -> usize;
            fn sl_report_op(report: Owned<Report>) -> usize;
        }
        unsafe {
            (
                sl_report_body(self.share()),
                sl_report_block(self.share()),
                sl_report_op(self.share()),
            )
        }
    }
}
