module

public import ANNS.ChapterIII.UedaConnectedGauge
public import ANNS.ChapterIII.UedaGaugeMinimum

/-! # ANNS III.2.204. Separation of unitary classes using an attained minimum -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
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

theorem class_zero (hu : iSup U = ⊤) (G : Type) [AddCommGroup G] :
    classOf hu (0 : Edges U G) (map_zero _) = 0 := by
  unfold classOf
  rw [(cl_zero_iff _ _).mpr ⟨0,map_zero _⟩,map_zero]

theorem small_zero {a : Edges U ℝ} (h : Small a 0) : a = 0 := by
  funext t
  apply Subtype.ext
  funext y
  have e := h (t 0) (t 1) y.val (y.property 0) (y.property 1)
  rw [Transition.value_eq _ t y,abs_nonpos_iff] at e
  exact e

variable {a : Edges U Torus}

theorem class_zero_of_distance (hu : iSup U = ⊤) (ha : Closed a)
    (e : distance U (transition a) = 0) : classOf hu a ha = 0 := by
  have d := minimum (unitary a)
  rw [e] at d
  obtain ⟨b,hb,eq,h⟩ := small_transition hu ha d zero_le_one
  rw [zero_div] at h
  obtain rfl := small_zero h
  rw [← eq,class_zero,map_zero]

theorem distance_zero (U : I → Opens X) :
    distance U (transition (0 : Edges U Torus)) = 0 := by
  refine le_antisymm (distance_le ⟨le_rfl,fun _ => 1,fun _ => norm_one,?_⟩)
    (distance_nonneg (unitary _))
  intro i j x hi hj
  have e : Transition.value (0 : Edges U Torus) i j x = 0 := by
    unfold Transition.value
    split <;> rfl
  rw [transition,e,mul_one]
  exact le_of_eq (by change ‖(1:ℂ) - 1‖ = 0; rw [sub_self,norm_zero])

theorem distance_eq_zero (hu : iSup U = ⊤) (hc : ∀ i, IsConnected (U i : Set X))
    (ha : Closed a) : distance U (transition a) = 0 ↔ classOf hu a ha = 0 := by
  refine ⟨class_zero_of_distance hu ha,fun e => ?_⟩
  rw [class_distance hu hc ha _ (e.trans (class_zero hu Torus).symm)]
  exact distance_zero U

end ANNS.ChapterIII.UedaEstimate.Cech
