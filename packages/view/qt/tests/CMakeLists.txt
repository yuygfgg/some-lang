some_add_c_shim(view_qt_driver driver.cpp dispatch.hpp lifecycle.cpp editor.cpp)
target_link_libraries(view_qt_driver PRIVATE view_qt)
# Only a test project retains the last raster image. A client may list
# the test package before the backend in its dependency table.
cmake_language(DEFER DIRECTORY "${CMAKE_SOURCE_DIR}"
    CALL target_compile_definitions view_qt PRIVATE VIEW_QT_TESTING)
