add_library(some_llhttp STATIC vendor/src/api.c vendor/src/http.c vendor/src/llhttp.c)
target_include_directories(some_llhttp PUBLIC vendor/include)
some_add_c_shim(some_http shim.c)
target_link_libraries(some_http PRIVATE some_llhttp)
