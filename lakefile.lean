import Lake
open Lake DSL

package moist where
  version := v!"0.1.0"

-- Build the Zig FFI static library (plutuz CEK machine)
extern_lib libplutuz_ffi (pkg : NPackage _) := do
  let ffiName := nameToStaticLib "plutuz_ffi"
  let blstName := nameToStaticLib "blst"
  proc {
    cmd := "env"
    args := #["-u", "DYLD_LIBRARY_PATH", "-u", "LD_LIBRARY_PATH", "zig", "build"]
    cwd := pkg.dir / "ffi"
  }
  let zigOut := pkg.dir / "ffi" / "zig-out" / "lib"
  IO.FS.createDirAll pkg.staticLibDir
  IO.FS.writeBinFile (pkg.staticLibDir / ffiName) (← IO.FS.readBinFile (zigOut / ffiName))
  IO.FS.writeBinFile (pkg.staticLibDir / blstName) (← IO.FS.readBinFile (zigOut / blstName))
  return pure (pkg.staticLibDir / ffiName)

-- blst dependency (symbols referenced by plutuz_ffi)
extern_lib libblst (pkg : NPackage _) := do
  return pure (pkg.staticLibDir / nameToStaticLib "blst")

-- C shim wrapping lean.h inline functions for Zig FFI
extern_lib liblean_shim (pkg : NPackage _) := do
  let leanIncDir := (← getLeanSysroot) / "include"
  let name := nameToStaticLib "lean_shim"
  let oFile := pkg.buildDir / "ffi" / "lean_shim.o"
  IO.FS.createDirAll (pkg.buildDir / "ffi")
  proc {
    cmd := "cc"
    args := #["-c", "-O2", "-I", leanIncDir.toString,
              "-o", oFile.toString,
              (pkg.dir / "ffi" / "lean_shim.c").toString]
  }
  proc {
    cmd := "ar"
    args := #["rcs", (pkg.staticLibDir / name).toString, oFile.toString]
  }
  return pure (pkg.staticLibDir / name)

-- PlutusCore (private sc-fvt repo) is only used by Test/Onchain/{CompileFvt,Demo}.
-- `lake -Kci build` skips it so public CI can build the `Moist` library.
meta if get_config? ci |>.isNone then
require PlutusCore from git "https://github.com/input-output-hk/sc-fvt" @ "staging" / "PlutusCore"
require «Blaster» from git
  "https://github.com/input-output-hk/Lean-blaster" @ "staging"

@[default_target]
lean_lib Moist where
  precompileModules := true

lean_lib Test

lean_exe moist where
  root := `Main

@[test_driver]
lean_exe tests where
  root := `TestMain

lean_exe opt_bench where
  root := `Test.VerifiedOptBench

lean_exe nft_test where
  root := `Test.Onchain.Testing

lean_exe conformance where
  root := `Test.CEK.Conformance

lean_exe ptah_test where
  root := `Test.Ptah

lean_exe mir_audit where
  root := `Test.MIR.AuditMain

lean_exe pass_audit where
  root := `Test.MIR.PassAuditMain

lean_exe mir_opportunity_bench where
  root := `Test.MIR.OpportunityMain

lean_exe validator_comparison where
  root := `Test.Comparison.Main

lean_exe recursion_bench where
  root := `Test.Comparison.RecursionBench

lean_exe checked_branch_bench where
  root := `Test.Comparison.CheckedBranchBench

lean_exe cross_bench_export where
  root := `Test.Comparison.CrossExport

lean_exe cape_export where
  root := `Test.Comparison.CapeExport

lean_exe fuzz_real where
  root := `Test.MIR.FuzzRealMain

lean_exe fuzz_validators where
  root := `Test.MIR.FuzzValidatorsMain
