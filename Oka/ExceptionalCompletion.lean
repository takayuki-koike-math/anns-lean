module

public import Oka.ExceptionalPowers
public import Oka.StalkCompletion

/-! On a finite-dimensional analytic stalk the canonical map to its completion is bijective. The exponent is bounded by its dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre ComplexStalk
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {U V : Opens Y} {E L : Set Y} {p : Y}

theorem adic_onto {R : Type} [CommRing R] (I : Ideal R) (V : Type)
    [AddCommGroup V] [Module R V] {n : ℕ} (h : filtration I V n = ⊥) :
    Function.Surjective (AdicCompletion.of I V) := by
  intro v
  obtain ⟨x,hx⟩ := Submodule.Quotient.mk_surjective _ (v.val n)
  refine ⟨x,AdicCompletion.ext fun k => ?_⟩
  obtain ⟨y,hy⟩ := Submodule.Quotient.mk_surjective _ (v.val (n+k))
  have hn := v.property (Nat.le_add_right n k)
  have hk := v.property (Nat.le_add_left k n)
  rw [← hy,← hx] at hn
  have e : y = x := by
    have t := (Submodule.Quotient.eq (filtration I V n) (x := y) (y := x)).mp hn
    rw [h,Submodule.mem_bot,sub_eq_zero] at t
    exact t
  subst y
  rw [← hy] at hk
  exact hk

variable (M) (p) (D : Thickening S B) (b : Atlas B)
variable (hM : M.IsFiniteType) (hd : FiniteDimensional ℂ (G c M p))
include hM b hd

theorem annihilation :
    let _ := StalkRing.ring D p
    let _ := StalkModule.structureAt c M p
    filtration (StalkRing.maximal D p) (G c M p) (Module.finrank ℂ (G c M p)) = ⊥ := by
  let _ := StalkRing.ring D p
  let _ := Module.compHom (StalkRing.stalk S p) (StalkModule.constants c p)
  let _ := StalkModule.structureAt c M p
  let _ := StalkModule.tower c M p
  exact killed _ _ (StalkModule.krull c M p D b hM _ (StalkModule.maximal_ne_top p D b))

theorem complete :
    Function.Bijective (StalkModule.toHat c M p D) := by
  let _ := StalkRing.ring D p
  let _ := StalkModule.structureAt c M p
  refine ⟨StalkModule.toHat_injective c M p D b hM,?_⟩
  change Function.Surjective (AdicCompletion.of (StalkRing.maximal D p) (G c M p))
  exact adic_onto (StalkRing.maximal D p) (G c M p) (n := Module.finrank ℂ (G c M p))
    (annihilation c M p D b hM hd)
end Oka.Grauert.Exceptional
