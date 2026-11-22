cmake_minimum_required(VERSION 3.20)
project(some_native LANGUAGES C CXX)

# A shim target contains C sources that implement some-lang FFI declarations.
function(some_add_c_shim target)
    foreach(source IN LISTS ARGN)
        file(REAL_PATH "${source}" path BASE_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}")
        if(path STREQUAL SOME_FINAL_OUTPUT)
            message(FATAL_ERROR "Output would overwrite C shim: ${path}")
        endif()
    endforeach()
    add_library(${target} STATIC ${ARGN})
    target_compile_features(${target} PRIVATE c_std_11)
    target_include_directories(${target} PRIVATE "${SOME_FFI_INCLUDE_DIR}")
    target_compile_options(${target} PRIVATE -include "${SOME_FFI_INCLUDE_DIR}/some_lang_ffi.h")
endfunction()

add_executable(some_program)
set_target_properties(some_program PROPERTIES
    RUNTIME_OUTPUT_DIRECTORY "${CMAKE_BINARY_DIR}/out/$<CONFIG>")
include(inputs.cmake)
