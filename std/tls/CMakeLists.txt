find_package(Botan 3.13 CONFIG REQUIRED COMPONENTS tls13 x509 certstor_system pem system_rng)

some_add_c_shim(some_tls shim.cpp)
target_compile_features(some_tls PRIVATE cxx_std_20)

# Share the same imported target across CMake package directories.
if(TARGET botan::botan)
    set(botan botan::botan)
else()
    set(botan botan::botan-static)
endif()
get_target_property(shared_target ${botan} IMPORTED_GLOBAL)
if(NOT shared_target)
    set_property(TARGET ${botan} PROPERTY IMPORTED_GLOBAL TRUE)
endif()
target_link_libraries(some_tls PRIVATE ${botan})

if(APPLE AND NOT TARGET botan::botan)
    target_link_libraries(some_tls PRIVATE "-framework CoreFoundation" "-framework Security")
endif()
