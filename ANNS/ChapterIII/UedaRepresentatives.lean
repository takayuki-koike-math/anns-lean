module

public import ANNS.ChapterIII.UedaFiniteDimension
public import ANNS.ChapterIII.UedaConnectedGauge

/-! # ANNS III.2.204. A bounded linear choice of representatives in a fixed cover -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Cech

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {U : I → Opens X} {V : J → Opens X}
attribute [local instance] realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Real

theorem Represents.section [Fintype I] {hu : iSup U = ⊤} (rep : Represents hu)
    (e : Class X ℝ ≃ₗ[ℝ] E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : Class X ℝ, ∃ z : closedArrays U,
      evaluateClass hu z = x ∧ ‖z.val‖ ≤ L * ‖e x‖ := by
  let := FiniteDimensional.of_surjective _ rep.surjective
  let := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  obtain ⟨s,hs⟩ := (evaluateClass hu).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr rep.surjective)
  have h : Function.RightInverse s (evaluateClass hu) := LinearMap.ext_iff.mp hs
  let l := (s.comp e.symm.toLinearMap).toContinuousLinearMap
  refine ⟨‖l‖,norm_nonneg l,fun x => ⟨l (e x),?_,l.le_opNorm _⟩⟩
  change evaluateClass hu (s (e.symm (e x))) = x
  rw [e.symm_apply_apply,h x]

theorem norm_turn (x : ℝ) : ‖UedaEstimate.point (turn x) - 1‖ ≤ 2 * π * |x| := by
  have h := (Kazama.delta_bounds x 1).2
  rw [Nat.cast_one,one_mul,Kazama.intDist_eq,Kazama.delta,pow_one] at h
  have k : |x - ↑(round x)| ≤ |x| := by simpa only [Int.cast_zero,sub_zero] using round_le x 0
  rw [point_turn,norm_sub_rev]
  exact h.trans (mul_le_mul_of_nonneg_left k (by positivity))

theorem turn_bound [Fintype I] (U : I → Opens X) (z : ArrayOf I) :
    GaugeBound U (transition (cm U (change X turn) 1 (constantEdges U z))) (2 * π * ‖z‖) := by
  refine ⟨by positivity,fun _ => 1,fun _ => norm_one,?_⟩
  intro i j x hi hj
  have e : cm U (change X turn) 1 (constantEdges U z) = marks U (turn ∘ z) := rfl
  rw [e,transition,marks_value U _ hi hj,mul_one,Function.comp_apply]
  refine (norm_turn _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm z ![i,j]

theorem class_le_turn [Fintype I] (hu : iSup U = ⊤)
    (hc : ∀ i, IsConnected (U i : Set X)) (a : Edges U Torus) (ha : Closed a)
    (z : closedArrays U) (h : onClass X turn (evaluateClass hu z) = classOf hu a ha) :
    distance U (transition a) ≤ 2 * π * ‖z.val‖ := by
  change onClass X turn (classOf hu (constantEdges U z.val) z.property) = _ at h
  rw [change_class] at h
  rw [← class_distance hu hc _ ha h]
  exact distance_le (turn_bound U z.val)

end ANNS.ChapterIII.UedaEstimate.Cech
