add_library(some_sqlite_engine STATIC vendor/sqlite3.c)
target_include_directories(some_sqlite_engine PUBLIC vendor)
target_compile_definitions(some_sqlite_engine PRIVATE
    SQLITE_THREADSAFE=1 SQLITE_OMIT_LOAD_EXTENSION
    SQLITE_ENABLE_FTS5 SQLITE_ENABLE_RTREE SQLITE_ENABLE_MATH_FUNCTIONS)
find_package(Threads REQUIRED)
target_link_libraries(some_sqlite_engine PUBLIC Threads::Threads)
if(UNIX)
    target_link_libraries(some_sqlite_engine PUBLIC m)
endif()

some_add_c_shim(sqlite_binding shim.c)
target_link_libraries(sqlite_binding PRIVATE some_sqlite_engine)
