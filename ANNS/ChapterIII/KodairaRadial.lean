module

public import ANNS.ChapterIII.KodairaParameter
public import ANNS.ChapterIII.MultiplierMetric
public import ANNS.ChapterIII.MultiplierBounded

/-! # ANNS III.2.136. The multiplier ideals (189) and (190) in an arbitrary centered chart -/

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

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)


variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {b : A.Pure k} (g : Fundamental.Metric b) {φ : X → EReal}


theorem chart_radial {a : ℝ} (hφ : Admissible (dV g) φ) (ha : 0 ≤ a)
    (hb : BoundedOff (φ ∘ parameter c) (ballLog a) (fun v ↦ v ≠ 0)) :
    (ideal A hφ).atPoint x =
      IsLocalRing.maximalIdeal (LocalRing A.object x) ^ (⌊a⌋₊ + 1 - (n+1)) := by
  apply Ideal.ext
  intro z
  obtain ⟨U,hu,f,rfl⟩ := A.object.space.presheaf.exists_germ_eq z
  rw [← centered_power c,centered_germ c,at_germ,near_parameter c g,
    radial ha hb (in_coordinates c hu f),Fintype.card_fin]

theorem chart_formula_190 (hφ : Admissible (dV g) φ) (j : ℕ)
    (hb : BoundedOff (φ ∘ parameter c) (ballLog ((n+1 : ℕ) + (j : ℝ))) (fun v ↦ v ≠ 0)) :
    (ideal A hφ).atPoint x =
      IsLocalRing.maximalIdeal (LocalRing A.object x) ^ (j+1) := by
  rw [chart_radial c g hφ (by positivity) hb,← Nat.cast_add,Nat.floor_natCast]
  congr 1
  omega

theorem chart_ideal_top {u : X → ℝ} (hu : ContinuousAt u x)
    (hφ : Admissible (dV g) φ) (he : φ =ᶠ[𝓝 x] fun y => (u y : EReal)) :
    (ideal A hφ).atPoint x = ⊤ := by
  apply bounded_stalk A hφ (C := |u x| + 1)
  filter_upwards [he,hu.abs.eventually (Iio_mem_nhds (show |u x| < |u x|+1 by linarith))] with y h hy
  exact ⟨_,h,le_of_lt hy⟩
end Multiplier

end ANNS.ChapterIII.ComplexGeometry
