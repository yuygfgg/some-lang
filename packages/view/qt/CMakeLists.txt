find_package(Qt6 6.5 REQUIRED COMPONENTS Core Gui Svg)
# List the SVG files as shim inputs so an edit invalidates the build cache.
set(icon_dir "${CMAKE_CURRENT_SOURCE_DIR}/../controls/icons")
file(GLOB icons CONFIGURE_DEPENDS "${icon_dir}/*.svg")
if(APPLE)
    enable_language(OBJCXX)
    find_library(VIEW_QT_APPKIT AppKit REQUIRED)
    set(cocoa_sources cocoa.mm)
    set_source_files_properties(cocoa.mm PROPERTIES COMPILE_OPTIONS "-fobjc-arc")
endif()
some_add_c_shim(view_qt
    bridge.cpp bridge.hpp
    window.cpp window.hpp snapshot.cpp local_path.hpp
    cocoa.hpp ${cocoa_sources}
    accessibility.cpp accessibility.hpp
    renderer.cpp renderer.hpp renderer_media.hpp
    renderer_filter.cpp renderer_filter.hpp
    ${icons})
qt6_add_resources(view_qt view_icons PREFIX "/view/icons" BASE "${icon_dir}" FILES ${icons})
target_compile_features(view_qt PUBLIC cxx_std_17)
target_include_directories(view_qt PUBLIC "${CMAKE_CURRENT_SOURCE_DIR}")
target_link_libraries(view_qt PUBLIC Qt6::Core Qt6::Gui PRIVATE Qt6::Svg)
if(APPLE)
    set_target_properties(view_qt PROPERTIES OBJCXX_STANDARD 17 OBJCXX_STANDARD_REQUIRED YES)
    target_link_libraries(view_qt PRIVATE "${VIEW_QT_APPKIT}")
endif()

# The interpreter uses a debug C host. Keep the per-pixel filter fast in
# that host without changing a native application's chosen optimization.
get_target_property(host_definitions some_program COMPILE_DEFINITIONS)
if("SL_INTERPRETER_HOST" IN_LIST host_definitions AND CMAKE_CXX_COMPILER_ID MATCHES "GNU|Clang")
    set_source_files_properties(renderer_filter.cpp PROPERTIES COMPILE_OPTIONS "-O2")
endif()
