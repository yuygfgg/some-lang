find_package(Qt6 REQUIRED COMPONENTS Core Gui)
some_add_c_shim(paint paint.cpp)
target_link_libraries(paint PRIVATE Qt6::Core Qt6::Gui)
