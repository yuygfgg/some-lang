# some-lang 解释器与原生后端的执行能力

初查基线为 `34bca01`，下文已计入本次修复。对齐目标覆盖源程序和有定义的 typed MIR，资源预算另计。FFI 的比较以同一宿主和语言公开的 C ABI 为前提。

**共用标准库和 C shim 后，仍要接通双向调用、外部事件唤醒以及多个阻塞外调的并发进展。** 泛型布局和 intrinsic 结果槽的两个可复现错误现已修复，原先两种没有生产者的 MIR 表示也已移除。

## 执行能力的差距

| 抽象能力 | LLVM 已支持的行为 | 解释器还缺什么 |
| --- | --- | --- |
| 跨语言双向调用 | 原生以生成的适配器调用用户包和标准库的 C 实现。C 可以在原线程同步回调语言闭包，闭包可以再调用 C。外调期间切片和回调上下文保持有效。 | 共用源码或加载同一动态库之后，还要完成值编解码、借用与切片写回、opaque handle、同任务回调重入和 abort 传播。同步回调需沿用原生后端对间接调用和析构的 NoPark 检查。完整 FFI 桥应该一次覆盖现有和未来符合签名约定的包。[语言 ABI](../src/types/ffi.rs) · [适配器](../src/native/ffi.rs) · [回调检查](../src/native/emit.rs) |
| 等待外部事件时保留执行状态 | 原生可以在任意深度的 some-lang 调用或析构中挂起当前任务，让同一 worker 执行其他任务，收到 I/O 完成、signal 或 selector 结果后恢复。 | VM 已实现语言内的任务切换、join 和生成器挂起。其等待状态目前只记录所等待任务的身份。需要让外部生产者注册和唤醒 MIR 任务，在等待期间保留返回位置、结果槽、缓冲区和借用。现有 C 事件订阅直接存 `sl_task *`，signal 直接向原生 worker 入队，单纯链接这份库无法唤醒 VM。[VM 任务状态](../src/runtime/machine/tasks.rs) · [原生事件订阅](../src/native/scheduler.c) · [任务等待入口](../src/native/io_wait.c) |
| 一个任务阻塞在任意 C 代码时，其他任务仍能进入宿主 | 原生多 worker 能让两个语言任务同时处于不同的 C 调用中。一个 shim 可以等待另一个任务在 C 中发出的条件变量通知。 | 在单线程 VM 上内联执行同步 `ffi_call` 会使整个 VM 阻塞。`no_park` 也不能证明 C 函数不会阻塞 OS 线程。支持协作式事件等待只覆盖主动注册事件的操作。若要覆盖任意合法 shim 的这类交互，还要支持并发在途的外调，并遵守线程亲和句柄和同线程回调的约定。[原生任务与 worker](implementation-decisions.md) · [C 调用约定](semantics.md) |

对齐的验收条件要检验操作的组合。两端都应当能执行同一份经过类型和所有权检查的 MIR，在允许的类型实参、目标位置和调用上下文中产生语言允许的结果。

若还要求让 comptime 调用**目标平台**的二进制库，需要单独选择执行环境。原生后端可以为其构建支持的目标生成带目标 ABI 的 ELF 或 Mach-O 程序。宿主 VM 加载的是宿主 ABI 的库。例如在 arm64 Mac 上生成 x86-64 产物时，若编译期依赖的行为必须取自 x86-64 库，就需要能运行该库的目标进程或等价执行环境。纯 MIR 计算则可以直接遵循目标的数值与布局规则。[本项目的构建目标](../src/native/target.rs)

## 已修复的 MIR 执行问题

### 通过泛型字段初始化嵌套值

```text
struct Point { x: i64; }
struct Slot<T> { value: T; }

fn main() -> void {
    let @s: Slot<Point>;
    s.value.x = 42;
    if (s.value.x != 42) { abort(); }
}
```

VM 用调用点的实参分配局部和组件存储。记录字段、枚举载荷会按所属实例替换类型参数，闭包、生成器和析构也保留或恢复所需的绑定。投影到空缺记录时，子 cell 起初都空缺，创建子存储也要检查写权限，并更新授权借用覆盖的范围。父字段被独占借用后，即使已通过引用移出该字段的值，检查器也会拒绝原所有者向其子字段写入。仍可通过持有独占权的引用恢复该值。[VM 实例和布局](../src/runtime/machine.rs) · [回归测试](../tests/interpreter_parity.rs)

### 将 intrinsic 结果直接写入记录字段

手写 MIR 可以把普通直接调用或 intrinsic 的结果赋给可变自有记录或元组的字段。检查入口会验证签名，把调用结果放进独立临时槽，再在该调用的正常返回边上清理旧值并移动到字段。这使借用、部分初始化和析构与普通赋值共用检查。间接调用、解引用和动态下标等组合由 MIR 生成方显式写出临时槽和赋值。VM 分派 intrinsic 时只解析一次结果位置，从该 cell 取得具体类型。[结果槽展开](../src/mir/call_results.rs) · [VM 分派](../src/runtime/machine.rs) · [正反例](../tests/interpreter_parity.rs)

`ResolvePlace` 及其 `PlaceHandle` 没有生产和使用保存句柄的配对路径。源赋值使用 `CheckPlace` 和保存目标的失效检查。按类型定义构造的 `CallableEnvironment(TypeDefId)` 也没有生产者。真实闭包由 `ClosureEnvironment { body }` 构造，隐藏环境参数继续携带捕获值和借用。[保存目标检查](../src/mir/saved_place.rs) · [闭包 MIR](../src/mir/body.rs)

## libffi 能补到哪里

两端可以复用现有的 `ForeignSignature` 描述语言侧签名。建议让 `build_runtime_program` 为外部 `BodyId` 保留符号、签名、私有运行时绑定标记和挂起分析结果，在 `Machine::execute_call` 分派宿主调用，并复用正常调用的实参所有权、返回目标和后续执行位置。普通库符号通过已加载的宿主动态库解析。相同 ABI 签名可复用 `ffi_cif`，由 `ffi_prep_cif` 准备，`ffi_call` 调用。此路径可独立于 Cargo 的 `native` feature，纯 MIR 求值仍可单独构建。[现有签名](../src/types/ffi.rs) · [运行时组装](../src/driver.rs) · [libffi 手册](https://github.com/libffi/libffi/blob/master/doc/libffi.texi)

| 绑定形状 | 解释器要承担的工作 |
| --- | --- |
| 标量、`void`、opaque handle | 按符号位、位宽及宿主 ABI 编解码，包括窄整数返回槽、`_Bool`、`size_t` 和浮点位型。为 `RuntimeValue` 增加可空的 opaque handle 表示，接通复制、观察和 `ffi_is_null`，保持各句柄类型的名义身份及已有的任务转移约束。[值表示](../src/runtime/value.rs) · [原生 ABI 用例](../tests/native_foreign_abi.rs) |
| `&[u8]`、`&mut [u8]` | 按视图顺序从 cell 拷入连续缓冲区，传指针和长度。正常返回后把可变缓冲区写回原切片，包括 C 返回错误码但已写过部分字节的情形。整个调用期间保留借用，支持空切片、子切片与不相交的可变切片。[原生复制与写回](../src/native/rt.c) |
| 同步回调 | C 接收函数指针和独立的 `void *ctx`。可以用 libffi closure 或按签名生成 C trampoline，在同一线程、同一个 VM 的当前任务上调用原闭包，再返回 C。保留捕获环境和借用直到外调返回。复用原生后端对**可达**回调的 NoPark 证明，覆盖嵌套调用和隐式析构。外层声明 `no_park` 仅是对 C 实现的承诺。还要定义回调 abort 的退出边界，保证 C 无法在语言 abort 后继续产生可见副作用。[回调契约](semantics.md) · [现有拒绝及死分支用例](../tests/native_parking.rs) · [libffi closure API](https://github.com/libffi/libffi/blob/master/doc/libffi.texi) |

实际探针把仓库的 `std/net/sockets.c` 编译为临时宿主共享库，用 `dlopen/dlsym` 解析符号，再用 libffi 3.5.2 调用 `some_net_address`。它把 `127.0.0.1` 和 `u16` 端口编码到 28 字节缓冲区，返回 0。将该缓冲区传给 `some_net_port`，读回 `4321`。这个实验覆盖了真实 shim 的 C ABI。VM 的借用检查和写回、包加载、回调及事件循环仍是后续实现项。[库声明](../std/net/raw.lang) · [C 实现](../std/net/sockets.c)

**包加载。** 当前 `some_add_c_shim` 生成静态库，CMake 将包及传递依赖链接到可执行文件，解释器无法直接加载这些归档。解释模式可以复用 manifest 的目标筛选、SDK 和生成头文件，另建宿主共享库，确保用到的 shim 符号被导出、静态成员以 PIC 编译并被实际链接。按包身份解析符号，延迟解析到可达绑定。在 REPL 中让库至少活到其最后一个句柄、回调及析构调用结束。SQLite 的纯同步绑定适合作为这一层的验收对象。[链接规则](../src/native/link.cmake) · [包选择和传递链接](../src/native/cmake.rs) · [SQLite 的静态依赖](../packages/sqlite/CMakeLists.txt)

**任务等待。** `sl_std_fd_read/write`、`sl_std_event_wait`、`sl_std_selector_wait` 等依赖当前原生 task，必要时调用 `sl_stack_suspend`。把这些地址直接交给 `ffi_call` 缺少正确的任务栈。建议根据模块加载器已验证的 `binding.runtime` 分派私有任务 ABI，普通同名 C 符号仍按包解析。为 MIR 调度器增加等待外部完成的任务状态，保存 continuation、借用和 I/O 缓冲区，完成通知回到 VM 后写回并唤醒。就绪队列为空但仍有外部操作在途时，应等待通知。普通阻塞 C 调用也可能占用唯一的 VM 线程，`no_park` 并不承诺调用耗时短。验收用单 worker 的管道读写、selector、定时器和 TCP 两任务往返。[私有 ABI 识别](../src/driver/modules.rs) · [原生等待实现](../src/native/io_wait.c) · [MIR 任务状态](../src/runtime/machine/tasks.rs) · [单 worker 管道用例](../tests/sync_io.rs)

若包本来就要编译 C，另一种选择是由同一签名生成带统一调用入口的 C 包装函数和回调 trampoline，省去动态构造调用约定，代价是每种新签名要编译适配器。现有适配器接收原生 `rt_cell`，直接复用它仍需转换 Rust VM 的 cell 和借用。LLVM ORC 适合后续需要原生执行速度的 REPL。引入它还要处理现有任务栈代码生成、运行时链接和会话生命周期。首版选择 MIR 可以直接复用逐步执行、源码定位和求值预算。[现有适配器](../src/native/ffi.rs) · [任务栈代码生成](../src/native/stack_codegen.rs) · [LLVM ORC](https://llvm.org/docs/ORCv2.html)

## 对 comptime 和 REPL 的影响

1. **纯 comptime 需要受检查的求值入口。** 从现有执行路径抽出非 `main` 入口，传入具体类型实参，再定义哪些结果可以冻结进目标常量池，以及从间接调用或析构进入宿主时的语义。现有常量池支持标量、unit 和不可变字节串。[驱动](../src/driver.rs) · [MIR 常量](../src/mir/mod.rs)
2. **REPL 加上会话生命周期。** 当前重复调用 `Machine::execute` 会重建机器。会话需要维持已提交值、函数及类型标识、活跃借用和析构义务。编译失败可以保留上一轮状态，已经发生的外部副作用不能重放。这个入口和会话模型是两端目前都未提供的新功能。[MIR 机器入口](../src/runtime/machine.rs) · [驱动](../src/driver.rs)
3. **运行时 REPL 的外部能力按控制流验收。** 选同步外调、C 回调进入 MIR 后再次外调、单 worker 等待外部事件、两个任务同时进入阻塞 shim 四种形状。增加新包时沿用同一个 ABI 和事件协议。已在 Linux x86-64 用同一个 SQLite 共享对象做过原生程序和 libffi 宿主探针对照，打开、建表、插入、读 rowid 和关闭成功。该实验验证了共享产物的可行性，VM 端到端执行仍待实现。[SQLite 实现](../packages/sqlite/shim.c) · [外部事件生产者](../tests/support/native/event_extension.c)
