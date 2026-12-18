module

public import Oka.TruncatedNullity

/-! Exact dimensions of the kernel and cokernel of a nonregular comparison in degree zero. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Truncation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable (M) (z : Coeff S ⊤) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open OnFibre
variable [T2Space X] [T1Space Y]
variable (a : Atlas A) (hp : ZeroOnlyAt D z p)
open FormalFibre
variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (h : Regular u M z) (hc : (D.map ⊤).comp c = b.scalars)


abbrev kernelDim (n : ℕ) := Module.finrank ℂ ↥(change u M z q c p a hp n).ker
abbrev cokernelDim (n : ℕ) :=
  Module.finrank ℂ (↥(level u M z q c p n) ⧸ (change u M z q c p a hp n).range)

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem failure {n : ℕ} (hk : 0 < kernelDim u M z q c p a hp n)
    (hl : 0 < cokernelDim u M z q c p a hp n) :
    ¬ Function.Injective (change u M z q c p a hp n) ∧
    ¬ Function.Surjective (change u M z q c p a hp n) := by
  constructor
  · intro e
    unfold kernelDim at hk
    rw [LinearMap.ker_eq_bot.mpr e] at hk
    simp at hk
  · intro e
    unfold cokernelDim at hl
    have := Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr e)
    exact hl.ne' Module.finrank_zero_of_subsingleton

include a hp h hf hM hc

theorem defects (k n : ℕ) :
    let N := term u M z (k+n)
    let d := Module.finrank ℂ ↥(level u M z 0 c p n) - transitionRank u M z 0 c p k n
    kernelDim u N z 0 c p a hp n = d ∧ cokernelDim u N z 0 c p a hp n = d := by
  have h1 := finite_level u M z 0 c p a hp b hf hM hc (k+n)
  have h2 := finite_level u M z 0 c p a hp b hf hM hc n
  have h3 : FiniteDimensional ℂ (higher u M z 0 c p (k+n)) :=
    Module.Finite.of_injective _ (atLevel u M z 0 c p a hp (k+n)).injective
  have h4 : FiniteDimensional ℂ ↥(level u (term u M z (k+n)) z 0 c p n) :=
    Module.Finite.of_injective _ (simplifyLevel u M z 0 c p a hp k n).injective
  let L := change u (term u M z (k+n)) z 0 c p a hp n
  have e := equal_dimensions u M z c p a hp h k n
  have e' := (simplifyLevel u M z 0 c p a hp k n).finrank_eq
  have r := change_rank u M z 0 c p a hp k n
  constructor
  · have j := L.finrank_range_add_finrank_ker
    unfold reductionDim at e
    rw [← r]
    exact (Nat.sub_eq_of_eq_add' (j.trans (e.trans e')).symm).symm
  · have j := L.range.finrank_quotient_add_finrank
    rw [← r]
    exact (Nat.sub_eq_of_eq_add (j.trans e').symm).symm

end Oka.Grauert.Truncation
