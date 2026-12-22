module

public import ANNS.ChapterIII.MultiplierModels

/-! # ANNS III.2.133. Identifying (189) and (190) in the local ring of the manifold -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open Hardy Oka.HolGerm Oka.Grauert.Cut VanishingOrder
open scoped Weierstrass ENat
variable {ι : Type} [Fintype ι] {a : ℝ}


variable [Nonempty ι] {A : Atlas (W ι)} {ψ : W ι → EReal}
    (hA : ∀ f : W ι → ℂ, A.Good f 0 ↔ AnalyticAt ℂ f 0)
    (hψ : Admissible volume ψ)

include hA in
theorem radial_stalk (ha : 0 ≤ a) (hb : BoundedOff ψ (ballLog a) (fun v ↦ v ≠ 0)) :
    (ideal A hψ).atPoint (0 : W ι) =
    IsLocalRing.maximalIdeal (LocalRing A.object (0 : W ι)) ^ (⌊a⌋₊ + 1 - Fintype.card ι) := by
  let e := EuclideanGerm.equivalence hA
  have h : Ideal.comap e (maximal (W ι)) =
      IsLocalRing.maximalIdeal (LocalRing A.object (0 : W ι)) := by
    apply Ideal.ext
    intro x
    rw [Ideal.mem_comap,show maximal (W ι) = IsLocalRing.maximalIdeal _ from
      Weierstrass.maximal_eq_ker.symm]
    change ¬ IsUnit (e x) ↔ ¬ IsUnit x
    apply not_congr
    exact ⟨fun hx ↦ (e.symm_apply_apply x) ▸ hx.map e.symm,fun hx ↦ hx.map e⟩
  rw [formula_189 hA hψ ha hb,← Ideal.map_symm,Ideal.map_pow,Ideal.map_symm,h]

include hA in
theorem formula_190_i
    (hb : BoundedOff ψ (ballLog (Fintype.card ι)) (fun v ↦ v ≠ 0)) :
    (ideal A hψ).atPoint (0 : W ι) =
    IsLocalRing.maximalIdeal (LocalRing A.object (0 : W ι)) := by
  rw [radial_stalk hA hψ (by positivity) hb,Nat.floor_natCast,
    show Fintype.card ι + 1 - Fintype.card ι = 1 by omega,pow_one]

include hA in
theorem formula_190_ii
    (hb : BoundedOff ψ (ballLog (Fintype.card ι + 1)) (fun v ↦ v ≠ 0)) :
    (ideal A hψ).atPoint (0 : W ι) =
    IsLocalRing.maximalIdeal (LocalRing A.object (0 : W ι)) ^ 2 := by
  rw [radial_stalk hA hψ (by positivity) hb,← Nat.cast_add_one,Nat.floor_natCast,
    show Fintype.card ι + 1 + 1 - Fintype.card ι = 2 by omega]

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
