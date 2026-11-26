/-
Control for the kernel replay: an ill-typed theorem `kernelPlant : 1 = 2` (proved by `Eq.refl 1`) is
added to the environment with the kernel check disabled. `leanchecker LeanClassics.KernelPlant` MUST
reject it. This module is not imported by `LeanClassics.lean`.
-/
import Lean
open Lean Elab Command

set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  addDecl (.thmDecl {
    name := `kernelPlant, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 1) (mkNatLit 2)
    value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 1) })
