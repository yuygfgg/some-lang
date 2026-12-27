find_package(Qt6 6.5 REQUIRED COMPONENTS Gui Svg)
some_add_c_shim(view_qt_pixels
    pixels.cpp benchmark.cpp ../renderer.cpp ../renderer.hpp ../renderer_media.hpp
    ../renderer_filter.cpp ../renderer_filter.hpp)
target_compile_features(view_qt_pixels PRIVATE cxx_std_17)
target_link_libraries(view_qt_pixels PRIVATE Qt6::Gui Qt6::Svg)
