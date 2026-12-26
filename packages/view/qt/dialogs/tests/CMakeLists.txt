cmake_minimum_required(VERSION 3.20)
project(test_file_chooser LANGUAGES CXX)
enable_testing()
option(VIEW_TEST_COCOA "Test AppKit sheets instead of the D-Bus portal" ${APPLE})
if(VIEW_TEST_COCOA)
    enable_language(OBJCXX)
    find_package(Qt6 6.5 REQUIRED COMPONENTS Gui)
    find_library(APPKIT AppKit REQUIRED)
    add_executable(test_cocoa cocoa_test.mm ../cocoa.mm ../panel.hpp)
    set_target_properties(test_cocoa PROPERTIES OBJCXX_STANDARD 17 OBJCXX_STANDARD_REQUIRED YES)
    target_compile_options(test_cocoa PRIVATE -fobjc-arc)
    target_link_libraries(test_cocoa PRIVATE Qt6::Gui "${APPKIT}")
    add_test(NAME cocoa COMMAND test_cocoa)
    set_tests_properties(cocoa PROPERTIES TIMEOUT 30 ENVIRONMENT
        "QT_QPA_PLATFORM=cocoa;QT_MAC_DISABLE_FOREGROUND_APPLICATION_TRANSFORM=1")
    return()
endif()

find_package(Qt6 6.5 REQUIRED COMPONENTS DBus Gui)
find_program(DBUS_RUN_SESSION dbus-run-session REQUIRED)

add_executable(test_portal portal_test.cpp ../portal.cpp ../panel.hpp)
set_target_properties(test_portal PROPERTIES AUTOMOC ON)
target_compile_features(test_portal PRIVATE cxx_std_17)
target_include_directories(test_portal PRIVATE ../..)
target_link_libraries(test_portal PRIVATE Qt6::DBus Qt6::Gui)

add_test(NAME portal COMMAND "${DBUS_RUN_SESSION}"
    "--config-file=${CMAKE_CURRENT_SOURCE_DIR}/session.conf" -- "${CMAKE_COMMAND}" -E env
    QT_QPA_PLATFORM=offscreen SOME_PRIVATE_PORTAL=1 "$<TARGET_FILE:test_portal>")
set_tests_properties(portal PROPERTIES TIMEOUT 20)
