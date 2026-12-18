module

public import ANNS.ChapterIII.PuncturedDisc

/-! # ANNS III.2.42. There is no continuous global choice of a sheet on a punctured disc -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace Ramification

namespace Square

open Metric

theorem no_section {r : ℝ} (hr : 0 < r) {s : ℂ → ℂ} (hs : ContinuousOn s (punctured r))
    (he : ∀ z ∈ punctured r, sq (s z) = z) : False := by
  let D := sq ⁻¹' punctured r
  have nz : ∀ w ∈ D, w ≠ 0 := by
    intro w hw
    exact (punctured_iff.mp (show w ∈ punctured (Real.sqrt r) by rwa [← preimage])).2
  let t := fun w ↦ s (sq w) / w
  have ht : ContinuousOn t D := (hs.comp regular.continuous.continuousOn
    (fun _ hw ↦ hw)).div continuousOn_id nz
  have hm : MapsTo t D (sq ⁻¹' {1}) := by
    intro w hw
    change (s (sq w) / w)^2 = 1
    rw [div_pow,show (s (sq w))^2 = w^2 from he _ hw,div_self (pow_ne_zero _ (nz w hw))]
  obtain ⟨w,hw⟩ := (connected hr).nonempty
  have hn : -w ∈ D := by
    change sq (-w) ∈ punctured r
    rwa [show sq (-w) = sq w by simp [sq]]
  have eq : t w = t (-w) :=
    (connected hr).isPreconnected.constant_of_mapsTo (finite 1).isDiscrete ht hm hw hn
  change s (sq w) / w = s (sq (-w)) / -w at eq
  rw [show sq (-w) = sq w by simp [sq],div_neg] at eq
  have hz := hm hw
  have hz' : 2 * t w = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact eq
  have hzero := (mul_eq_zero.mp hz').resolve_left two_ne_zero
  change sq (t w) = 1 at hz
  simp [hzero,sq] at hz

end Square

end Ramification

end Atlas

end ANNS.ChapterIII.ComplexGeometry
