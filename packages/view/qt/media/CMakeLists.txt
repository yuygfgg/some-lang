find_package(Qt6 6.5 REQUIRED COMPONENTS Multimedia)
some_add_c_shim(view_media media.cpp)
target_link_libraries(view_media PRIVATE view_qt Qt6::Multimedia)
