some_add_c_shim(some_net sockets.c)
target_compile_definitions(some_net PRIVATE
    $<$<PLATFORM_ID:Darwin>:_DARWIN_C_SOURCE>
    $<$<PLATFORM_ID:Linux>:_DEFAULT_SOURCE>)
