module

public import Oka.StalkModuleKrull
public import Mathlib.RingTheory.Nakayama

/-! Nakayama in the actual analytic local ring for a finite type sheaf, with no choice of equations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
variable (c) (M) (p)
variable (D : Thickening S B)
 (b : Atlas B) (hM : M.IsFiniteType)


include b hM

theorem generators :
    let _ := StalkRing.ring D p
    let _ := structureAt c M p
    ∀ (N : Submodule (stalk S p) (G c M p)) (I : Ideal (stalk S p)), I ≤ maximal D p →
      ⊤ ≤ N ⊔ I • (⊤ : Submodule (stalk S p) (G c M p)) → N = ⊤ := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  have := finite c M p hM
  dsimp only
  intro N I h e
  exact top_unique (Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
    (h.trans ((StalkRing.jacobson D b p).trans Ideal.jacobson_bot).le) e)

theorem nakayama (I : Ideal (stalk S p)) (hi : I ≤ maximal D p) (n : ℕ) :
    let _ := StalkRing.ring D p
    let _ := structureAt c M p
    (∀ x : G c M p, x ∈ I^(n+1) • (⊤ : Submodule (stalk S p) (G c M p))) →
      Subsingleton (G c M p) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  have := finite c M p hM
  dsimp only
  intro h
  have he : (⊤ : Submodule (stalk S p) (G c M p)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (I^(n+1)) _ Module.Finite.fg_top
      (fun x _ => h x) ((Ideal.pow_le_self (Nat.succ_ne_zero _)).trans
        (hi.trans ((StalkRing.jacobson D b p).trans Ideal.jacobson_bot).le))
  refine _root_.subsingleton_of_forall_eq 0 fun x => ?_
  change x ∈ (⊥ : Submodule (stalk S p) (G c M p))
  rw [← he]
  exact Submodule.mem_top

end Oka.Grauert.StalkModule
