use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{check_main, compile_source};
use some_lang::native::LinkInputs;
#[path = "support/native.rs"]
mod native;
use std::fs;

fn expect_binding(source: &str, c_source: &str, status: i32, expected: &[u8]) {
    let program = compile_source("ffi.lang", source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let shim = dir.path().join("binding.c");
    fs::write(&shim, c_source).unwrap();
    let inputs = LinkInputs {
        c_shims: vec![shim],
        ..Default::default()
    };
    native::expect_with_inputs(&checked, &inputs, &[false, true], status, expected);
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn foreign_longjmp_preserves_signal_delivery_on_return_and_callback() {
    expect_binding(
        r#"
        extern "C" fn jump() -> void;
        extern "C" fn delivered() -> bool no_park;
        extern "C" fn nested(check: fn() -> bool) -> bool no_park model { check() }
        fn verify() -> void {
            unsafe { jump(); }
            if (!unsafe { delivered() }) { abort(); }
            if (!unsafe { nested(|| unsafe { delivered() }) }) { abort(); }
        }
        fn main() -> void {
            verify();
            join(spawn(|| verify()));
        }
        "#,
        r#"
        #include <setjmp.h>
        #include <signal.h>
        #include <string.h>

        // Some Darwin arm64 releases restore SS_ONSTACK from bytes that
        // setjmp left untouched. The initial contents must have no effect.
        void jump(void) {
            jmp_buf env;
            memset(env, 1, sizeof env);
            if (!setjmp(env)) longjmp(env, 1);
        }

        _Bool nested(_Bool (*check)(void *), void *ctx) {
            jump();
            _Bool result = check(ctx);
            jump();
            return result;
        }

        static stack_t alt;
        static volatile sig_atomic_t on_stack;
        static void handler(int signo) {
            char local;
            on_stack = (uintptr_t)&local - (uintptr_t)alt.ss_sp < alt.ss_size;
        }

        _Bool delivered(void) {
            if (sigaltstack(NULL, &alt) || (alt.ss_flags & SS_ONSTACK)) return 0;
            // The interpreter host uses ordinary OS stacks.
            if (alt.ss_flags & SS_DISABLE) return 1;
            struct sigaction old, sa = { .sa_handler = handler, .sa_flags = SA_ONSTACK };
            sigemptyset(&sa.sa_mask);
            if (sigaction(SIGUSR1, &sa, &old)) return 0;
            on_stack = 0;
            int error = raise(SIGUSR1);
            return !sigaction(SIGUSR1, &old, NULL) && !error && on_stack;
        }
        "#,
        0,
        b"",
    );
}

#[test]
fn c_calls_a_capturing_closure_and_preserves_scalar_bits_at_both_optimization_levels() {
    expect_binding(
        r#"
        import /fmt/raw as out;
        extern "C" fn sample(@visit: fn(i8, f64) -> f32) -> f32;
        extern "C" fn marker() -> i8;
        fn main() -> void {
            let @count: i64 = 0;
            let value = unsafe { sample(|v: i8, scale: f64| with (p = &mut count) {
                *p += 1;
                ((v as f64) * scale + (*p as f64)) as f32
            }) };
            out::write_i64(count);
            out::write_i64(value as i64);
            out::write_i64(unsafe { marker() } as i64);
        }
    "#,
        r#"
        #include "some_lang_ffi.h"
        float sample(float (*visit)(void *, int8_t, double), void *ctx) {
            float first = visit(ctx, -4, 3.5);
            float second = visit(ctx, -4, 3.5);
            return first == -13.0f ? second : 99.0f;
        }
        int8_t marker(void) { return -120; }
    "#,
        0,
        b"2-12-120",
    );
}

#[test]
fn http_callbacks_do_not_capture_user_c_symbols() {
    expect_binding(
        r#"
        import /fmt/raw as out;
        import /http as http;
        extern "C" fn value() -> i32 model { 20 }
        extern "C" fn method() -> i32 model { 21 }
        extern "C" fn TARGET() -> i32 model { 1 }
        fn main() -> void {
            out::write_i64(unsafe { value() + method() + TARGET() } as i64);
        }
        "#,
        r#"
        int32_t value(void) { return 20; }
        int32_t method(void) { return 21; }
        int32_t TARGET(void) { return 1; }
        "#,
        0,
        b"42",
    );
}

#[test]
fn c_shims_can_define_their_own_boolean_names() {
    expect_binding(
        r#"
        import /fmt/raw as out;
        extern "C" fn invert(b: bool) -> bool model { !b }
        fn main() -> void {
            if (unsafe { invert(false) }) { out::write_bytes("ok"); }
        }
        "#,
        r#"
        typedef enum { false, true } bool;
        _Bool invert(_Bool b) {
            bool result = b ? false : true;
            return result;
        }
        "#,
        0,
        b"ok",
    );
}

#[test]
fn binding_symbols_can_match_header_guard_names() {
    expect_binding(
        r#"
        import /fmt/raw as out;
        extern "C" fn SOME_LANG_FFI_H() -> i32 model { 41 }
        extern "C" fn SOME_LANG_RT_H() -> i32 model { 1 }
        fn main() -> void {
            let total = unsafe { SOME_LANG_FFI_H() + SOME_LANG_RT_H() };
            out::write_i64(total as i64);
        }
    "#,
        r#"
        #include "some_lang_ffi.h"
        int32_t SOME_LANG_FFI_H(void) { return 41; }
        int32_t SOME_LANG_RT_H(void) { return 1; }
    "#,
        0,
        b"42",
    );
}

#[test]
fn task_io_does_not_capture_user_c_symbols() {
    expect_binding(
        r#"
        import /fmt/raw as out;
        extern "C" fn some_async_fd_close(fd: i32) -> i32 model { 42 }
        extern "C" fn some_async_fd_write() -> i32 model { 7 }
        extern "C" fn some_event_wait() -> i32 model { 3 }
        fn main() -> void {
            out::write_i64(unsafe { some_async_fd_close(-1) } as i64);
            out::write_i64(unsafe { some_async_fd_write() } as i64);
            out::write_i64(unsafe { some_event_wait() } as i64);
        }
        "#,
        r#"
        int32_t some_async_fd_close(int32_t fd) { return fd == -1 ? 42 : 0; }
        int32_t some_async_fd_write(void) { return 7; }
        int32_t some_event_wait(void) { return 3; }
        "#,
        0,
        b"4273",
    );
}

#[test]
fn callbacks_round_trip_opaque_handles_and_null() {
    expect_binding(
        r#"
        import /fmt/raw as out;
        extern "C" type Token;
        extern "C" fn visit_handles(@visit: fn(Token) -> Token) -> bool model {
            let _ = visit(model_unknown::<Token>());
            let _ = visit(model_unknown::<Token>());
            model_unknown::<bool>()
        }
        fn main() -> void {
            let @digits: i64 = 0;
            let same = unsafe { visit_handles(|p: Token| with (seen = &mut digits) {
                *seen = *seen * 10 + if (ffi_is_null(p)) { 0 } else { 1 };
                p
            }) };
            out::write_i64(digits);
            if (same) { out::write_bytes("Y"); }
        }
    "#,
        r#"
        #include "some_lang_ffi.h"
        _Bool visit_handles(void *(*visit)(void *, void *), void *ctx) {
            int token;
            void *first = visit(ctx, &token);
            void *second = visit(ctx, NULL);
            return first == &token && second == NULL;
        }
    "#,
        0,
        b"10Y",
    );
}

#[test]
fn byte_arguments_observe_only_the_borrowed_ranges_including_empty_views() {
    expect_binding(
        r#"
        import /fmt/raw as out;
        extern "C" fn patch(dst: &mut [u8], src: &[u8]) -> bool no_park;
        fn main() -> void {
            let @buf: Array<u8> = [65, 66, 67];
            let @fixed: [u8; 3] = [68, 69, 70];
            let @empty = array::<u8>();
            unsafe {
                if (!patch(&mut empty[..], "")) { abort(); }
                if (!patch(&mut fixed[1..2], &"abc"[1..2])) { abort(); }
                if (!patch(&mut buf[1..2], &fixed[1..2])) { abort(); }
                let (left, right) = split_at(&mut buf[..], 2);
                if (!patch(&mut right[..], &left[1..2])) { abort(); }
            }
            out::write_bytes(&buf[..]);
            out::write_bytes(&fixed[..]);
        }
    "#,
        r#"
        #include "some_lang_ffi.h"
        _Bool patch(uint8_t *dst, size_t n, const uint8_t *src, size_t m) {
            if (!dst || !src || n != m || n > 1) return 0;
            if (n) dst[0] = src[0];
            return 1;
        }
    "#,
        0,
        b"AbbDbF",
    );
}

#[test]
fn callback_parameters_use_their_declared_widths_and_result_type() {
    expect_binding(
        r#"
        import /fmt/raw as out;
        extern "C" type Token;
        extern "C" fn invoke_typed(f: fn(bool, u8, i16, u32, usize, f32, Token) -> i16) -> i16
            no_park model { f(true, 250, -512, 4000000000, 9, 2.5, model_unknown::<Token>()) }
        fn main() -> void {
            let value = unsafe { invoke_typed(|flag: bool, a: u8, b: i16, c: u32,
                                                n: usize, scale: f32, token: Token| {
                if (flag && a == 250 && c == 4000000000 && n == 9 && scale == 2.5
                    && !ffi_is_null(token)) {
                    b + 1
                } else { 0 }
            }) };
            out::write_i64(value as i64);
        }
    "#,
        r#"
        #include "some_lang_ffi.h"
        int16_t invoke_typed(int16_t (*f)(void *, _Bool, uint8_t, int16_t, uint32_t,
                                           size_t, float, void *), void *ctx) {
            int token;
            return f(ctx, 1, 250, -512, UINT32_C(4000000000), 9, 2.5f, &token);
        }
    "#,
        0,
        b"-511",
    );
}

#[test]
fn a_wide_foreign_call_rebuilds_stack_arguments_after_a_join() {
    expect_binding(
        r#"
        import /fmt/raw as out;
        extern "C" fn wide(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64,
            h: i64, i: i64, j: i64, x: f64, y: f64) -> i64 model { 1 }
        fn main() -> void {
            let task = spawn(|| 9);
            let n = join(move task);
            out::write_i64(unsafe { wide(1, 2, 3, 4, 5, 6, 7, 8, n, 10, 2.5, 0.25) });
        }
        "#,
        r#"
        #include "some_lang_ffi.h"
        int64_t wide(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f,
                     int64_t g, int64_t h, int64_t i, int64_t j, double x, double y) {
            return a+b+c+d+e+f+g+h + 100*i + 1000*j + (int64_t)(10*x+100*y);
        }
        "#,
        0,
        b"10986",
    );
}

#[test]
fn standard_output_and_shim_bytes_share_a_stream_up_to_abort() {
    expect_binding(
        r#"
        import /fmt/raw as out;
        extern "C" fn write_bytes() -> void model {}
        fn main() -> void {
            out::write_bytes("before");
            unsafe { write_bytes(); }
            out::write_i64(-7);
            abort();
        }
        "#,
        r#"
        #include <unistd.h>
        void write_bytes(void) {
            const unsigned char bytes[] = { 0, 255 };
            if (write(STDOUT_FILENO, bytes, sizeof(bytes)) != sizeof(bytes)) _exit(1);
        }
        "#,
        3,
        b"before\x00\xff-7",
    );
}

#[test]
fn c_records_share_their_layout_across_values_borrows_and_slices() {
    expect_binding(
        r#"
        import /fmt/raw as out;
        extern "C" struct Packet {
            tag: u8;
            coords: [Point; 2];
            stamp: u64;
            flags: [[bool; 2]; 2];
        }
        extern "C" struct Point { x: f32; y: f32; }
        extern "C" fn point(p: Point) -> Point;
        extern "C" fn make_packet(p: Point) -> Packet;
        extern "C" fn transform(p: Packet, origin: &Point, result: &mut Packet) -> Packet;
        extern "C" fn shift(p: &mut [Packet], weights: &[i32], total: &mut i64) -> usize;
        extern "C" fn inspect(p: &[Packet], total: &i64) -> bool;
        fn main() -> void {
            let origin = unsafe { point(Point { x: 3.0, y: 4.0 }) };
            let @p = unsafe { make_packet(origin) };
            let q = unsafe { transform(p, &origin, &mut p) };
            if (p.stamp != 42 || q.stamp != 41 || !p.flags[1][0]) { abort(); }
            let @packets: Array<Packet> = [q, p, q];
            let weights: [i32; 2] = [5, -7];
            let @total: i64 = -2;
            if (unsafe { shift(&mut packets[1..], &weights[..], &mut total) } != 2) { abort(); }
            if (!unsafe { inspect(&packets[..], &total) }) { abort(); }
            if (unsafe { shift(&mut packets[0..0], &weights[0..0], &mut total) } != 0) { abort(); }
            if (packets[0].tag != 1 || packets[1].tag != 6 || packets[2].coords[1].y != -3.0) { abort(); }
            out::write_i64(total);
        }
        "#,
        r#"
        _Static_assert(sizeof(Packet) == 40, "record stride");
        _Static_assert(offsetof(Packet, stamp) == 24, "nested alignment");
        Point point(Point p) { return (Point){p.x + 2, p.y}; }
        Packet make_packet(Point p) {
            return (Packet){ .tag = 1, .coords = { p, p }, .stamp = 41, .flags = {{0, 1}, {1, 0}} };
        }
        Packet transform(Packet p, const Point *origin, Packet *result) {
            if (origin->x != 5 || p.coords[0].x != 5 || !p.flags[0][1]) p.stamp = 0;
            *result = p;
            result->stamp++;
            return p;
        }
        size_t shift(Packet *p, size_t n, const int32_t *w, size_t m, int64_t *sum) {
            if (!p || !w || n != m || (uintptr_t)p % _Alignof(Packet)) return 99;
            for (size_t i = 0; i < n; i++) {
                p[i].tag += 5;
                p[i].coords[1].y += w[i];
                *sum += p[i].stamp;
            }
            return n;
        }
        _Bool inspect(const Packet *p, size_t n, const int64_t *sum) {
            return n == 3 && *sum == 81 && p[1].coords[1].y == 9;
        }
        "#,
        0,
        b"81",
    );
}

#[test]
fn references_preserve_fixed_array_dimensions_and_handle_identity() {
    expect_binding(
        r#"
        import /fmt/raw as out;
        extern "C" type Token;
        extern "C" struct Item { token: Token; weight: f64; }
        extern "C" fn sample_item() -> Item;
        extern "C" fn update_item(i: &mut Item, a: &[i16; 3], b: &mut [[i16; 3]]) -> bool;
        extern "C" fn read_item(i: &Item, t: &Token) -> i64;
        fn main() -> void {
            let @i = unsafe { sample_item() };
            let a: [i16; 3] = [10, -6, 42];
            let @b: [[i16; 3]; 2] = [a, a];
            if (!unsafe { update_item(&mut i, &a, &mut b[..]) }) { abort(); }
            if (b[1][2] != -6 || b[0][1] != -6) { abort(); }
            out::write_i64(unsafe { read_item(&i, &i.token) });
        }
        "#,
        r#"
        static int token;
        Item sample_item(void) { return (Item){ &token, -0.5 }; }
        _Bool update_item(Item *i, const int16_t (*a)[3], int16_t (*b)[3], size_t n) {
            if (n != 2 || (*a)[2] != 42 || i->token != &token) return 0;
            b[1][2] = (*a)[1];
            i->weight *= (*a)[0];
            return 1;
        }
        int64_t read_item(const Item *i, void *const *p) {
            return *p == &token ? (int64_t)i->weight : 0;
        }
        "#,
        0,
        b"-5",
    );
}

#[test]
fn synchronous_callbacks_take_and_return_records_by_value() {
    expect_binding(
        r#"
        import /fmt/raw as out;
        extern "C" struct Reading { stamp: i64; samples: [i32; 4]; }
        extern "C" fn adjust(f: fn(Reading) -> Reading) -> Reading;
        fn main() -> void {
            let @n: i64 = 0;
            let r = unsafe {
                adjust(|r: Reading| with (count = &mut n) {
                    *count += 1;
                    Reading { stamp: r.stamp + *count, samples: r.samples }
                })
            };
            out::write_i64(r.stamp + (r.samples[2] as i64));
        }
        "#,
        r#"
        Reading adjust(Reading (*f)(void *, Reading), void *ctx) {
            Reading start = { 32, { 1, 2, 7, 8 } };
            return f(ctx, f(ctx, start));
        }
        "#,
        0,
        b"42",
    );
}
