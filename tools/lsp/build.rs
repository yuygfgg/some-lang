// Cargo applies linker arguments to targets in the declaring package only.
// The language server also links the embedded runtime for source expansion.
fn main() {
    let dir = std::env::var("DEP_SOME_LANG_LEAN_LIBDIR").expect("missing Lean runtime directory");
    println!("cargo:rustc-link-arg=-Wl,-rpath,{dir}");
}
