some_add_c_shim(some_fs fs.c)
target_compile_definitions(some_fs PRIVATE
    $<$<PLATFORM_ID:Darwin>:_DARWIN_C_SOURCE>
    $<$<PLATFORM_ID:Linux>:_GNU_SOURCE>)
