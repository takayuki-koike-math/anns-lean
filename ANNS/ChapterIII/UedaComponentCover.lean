module

public import ANNS.ChapterIII.UedaTripleTurns
public import ANNS.ChapterIII.UedaLinearEstimate

/-! # ANNS III.2.204. A finite decomposition with bounded real lifts of differences -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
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

theorem sub_class (h : iSup U = ⊤) (a b : Edges U G) (ha : Closed a) (hb : Closed b) :
    classOf h (a - b) (by unfold Closed; rw [map_sub,ha,hb,sub_self]) =
      classOf h a ha - classOf h b hb := by
  unfold classOf
  rw [cl_sub a b ha hb,map_sub]

theorem diff_class (hu : iSup U = ⊤) {z w : Phases I}
    (hz : Closed (marks U z)) (hw : Closed (marks U w)) (e : profile z = profile w) :
    onClass X turn (classOf hu _ (diff_closed hz hw e)) =
      classOf hu _ hz - classOf hu _ hw := by
  have eq : cm U (change X turn) 1 (marks U (diff z w)) = marks U z - marks U w := by
    funext t
    apply Subtype.ext
    funext x
    change turn (angle (z t) - angle (w t)) = z t - w t
    rw [map_sub,turn_angle,turn_angle]
  rw [change_class,← sub_class hu _ _ hz hw]
  exact congrArg (kappa (GX X Torus) 1 hu) (cl_eq_mk _ _ _ _ eq)

variable [CompactSpace X] [T2Space X] (A : ComplexGeometry.Atlas X)
    (φ : Class X ℝ →ₗ[ℝ] E)

include A in
/-- Profiles need not classify the components injectively. Equal profiles give
a real lift with a bound independent of both classes. -/
theorem finite_partition :
    ∃ (P : Type) (_ : Finite P) (p : Class X Torus → P) (B : ℝ), 0 ≤ B ∧
      ∀ x y : Class X Torus, p x = p y →
        ∃ u : Class X ℝ, onClass X turn u = x - y ∧ ‖φ u‖ ≤ B := by
  obtain ⟨J,_,V,hv,_,rep⟩ := class_cover A
  choose z hz h using rep Torus
  obtain ⟨B,hB,k⟩ := coordinates_bound A hv φ
  refine ⟨Profile J,inferInstance,fun x => profile (z x),B,hB,?_⟩
  intro x y e
  let t := diff_closed (hz x) (hz y) e
  refine ⟨classOf hv _ t,?_,?_⟩
  · rw [diff_class hv (hz x) (hz y) e,h,h]
  simpa only [mul_one] using k _ t 1 zero_le_one (diff_small _ _ _)

end ANNS.ChapterIII.UedaEstimate.Cech
