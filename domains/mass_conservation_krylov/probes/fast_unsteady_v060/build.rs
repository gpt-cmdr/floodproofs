//! Makes the engine's own channel fixture available as a module, after checking that the
//! checkout named by `FU_SRC` is a clean copy of the pinned commit.
use std::{env, fs, path::Path, process::Command};

const PIN: &str = "137af53e720ffa07bf11a5ff37ed805b07d23d46";

fn git(dir: &str, args: &[&str]) -> String {
    let out = Command::new("git").arg("-C").arg(dir).args(args).output().expect("run git");
    assert!(out.status.success(), "git {args:?} failed in FU_SRC");
    String::from_utf8(out.stdout).unwrap().trim().to_owned()
}

fn main() {
    println!("cargo:rerun-if-env-changed=FU_SRC");
    println!("cargo:rerun-if-changed=build.rs");
    let src = env::var("FU_SRC").expect("set FU_SRC to a checkout of the pinned engine commit");
    assert_eq!(git(&src, &["rev-parse", "HEAD"]), PIN, "FU_SRC is not the pinned commit");
    assert_eq!(git(&src, &["status", "--porcelain"]), "", "FU_SRC is modified");
    let fixture = Path::new(&src).join("crates/fast-unsteady-cli/tests/common/channel.rs");
    assert!(fixture.is_file());
    let out = Path::new(&env::var("OUT_DIR").unwrap()).join("fixture.rs");
    let path = fixture.to_str().unwrap();
    fs::write(out, format!("#[path = {path:?}]\npub mod channel;\n")).unwrap();
}
