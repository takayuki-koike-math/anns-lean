module

public import ANNS.ChapterIII.CurveCoverComparison

/-! # ANNS III.2.178. Extension across infinity of a normalized plane automorphism -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation


open Function
open Metric
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {p : ℂ → X} {z w : ℂ} {A : Atlas X}

variable (e : line.Biholo line)

theorem plane_diff : Differentiable ℂ e.e := fun z =>
  (line_good.mp (line_iff.mp (e.hol z))).differentiableAt

theorem plane_nonzero (z : ℂ) : deriv e.e z ≠ 0 := by
  have ht := ((plane_diff e.symm (e.e z)).hasDerivAt.comp z (plane_diff e z).hasDerivAt)
  have hd : deriv (e.symm.e ∘ e.e) z = 1 := by
    rw [show (e.symm.e ∘ e.e : ℂ → ℂ) = id from funext e.e.symm_apply_apply]
    exact (hasDerivAt_id z).deriv
  rw [ht.deriv] at hd
  exact right_ne_zero_of_mul (hd ▸ one_ne_zero)

def atInfinity (z : ℂ) := (e.e z⁻¹ - e.e 0)⁻¹

@[simp] theorem infinity_zero : atInfinity e 0 = 0 := by simp [atInfinity]

open Bornology

theorem infinity_cont : ContinuousAt (atInfinity e) 0 := by
  let hh := e.toHomeomorph.trans (Homeomorph.subRight (e.e 0))
  have ht : Tendsto hh (cobounded ℂ) (cobounded ℂ) := by
    rw [cobounded_eq_cocompact]
    exact hh.toCocompactMap.cocompact_tendsto'
  rw [continuousAt_iff_punctured_nhds,infinity_zero]
  exact tendsto_inv₀_cobounded.comp (ht.comp tendsto_inv₀_nhdsNE_zero)

theorem infinity_diff : Differentiable ℂ (atInfinity e) := by
  have h : ∀ z : ℂ,z ≠ 0 → DifferentiableAt ℂ (atInfinity e) z := by
    intro z hz
    apply (((plane_diff e z⁻¹).comp z (differentiableAt_id.inv hz)).sub_const (e.e 0)).inv
    exact sub_ne_zero.mpr (e.e.injective.ne (inv_ne_zero hz))
  intro z
  by_cases hz : z = 0
  · subst z
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (eventually_nhdsWithin_of_forall h) (infinity_cont e)).differentiableAt
  exact h z hz

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
