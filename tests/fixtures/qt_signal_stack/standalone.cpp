// Exercise the same signal-stack lifetime without the some-lang runtime.
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <signal.h>

extern "C" void qt_probe();
extern "C" bool qt_stack_ready();

int main() {
    stack_t stack{}, original{};
    stack.ss_sp = std::malloc(SIGSTKSZ);
    stack.ss_size = SIGSTKSZ;
    if (!stack.ss_sp || sigaltstack(&stack, &original)) return 2;
    qt_probe();
    bool ready = qt_stack_ready();
    if (original.ss_flags & SS_DISABLE) original.ss_size = MINSIGSTKSZ;
    int status = sigaltstack(&original, nullptr);
    std::fprintf(stderr, "restore=%d error=%d\n", status, status ? errno : 0);
    if (!status) std::free(stack.ss_sp);
    return !ready || status != 0;
}
