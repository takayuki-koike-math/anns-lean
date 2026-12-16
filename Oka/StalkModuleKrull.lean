module

public import Oka.StalkModuleFinite
public import Oka.AnalyticStalkNoetherian
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.AdicCompletion.Basic

/-! Krull separation for stalks of modules of finite type, including nonreduced coefficients. -/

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
variable (D : Thickening S B) (b : Atlas B) (hM : M.IsFiniteType)


include b hM

theorem krull (I : Ideal (stalk S p)) (hi : I ≠ ⊤) :
    let _ := StalkRing.ring D p
    let _ := structureAt c M p
    (⨅ n : ℕ, I^n • (⊤ : Submodule (stalk S p) (G c M p))) = ⊥ := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  let _ := StalkRing.isLocal D b p
  have := StalkRing.noetherian D b p
  have := finite c M p hM
  exact Ideal.iInf_pow_smul_eq_bot_of_isLocalRing I hi

theorem injective (I : Ideal (stalk S p)) (hi : I ≠ ⊤) :
    let _ := StalkRing.ring D p
    let _ := structureAt c M p
    Function.Injective (AdicCompletion.of I (G c M p)) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  dsimp only
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change x ∈ (⊥ : Submodule (stalk S p) (G c M p))
  rw [← krull c M p D b hM I hi,Submodule.mem_iInf]
  intro n
  apply (Submodule.Quotient.mk_eq_zero _).mp
  exact congrArg (fun v : AdicCompletion I (G c M p) => v.val n) hx

omit hM in
theorem maximal_ne_top : maximal D p ≠ ⊤ := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.isLocal D b p
  rw [maximal_eq D b p]
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top

theorem maximal_injective :
    let _ := StalkRing.ring D p
    let _ := structureAt c M p
    Function.Injective (AdicCompletion.of (maximal D p) (G c M p)) :=
  injective c M p D b hM _ (maximal_ne_top p D b)
end Oka.Grauert.StalkModule
