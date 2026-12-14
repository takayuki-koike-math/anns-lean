module

public import ANNS.ChapterI.RotateGluing

/-! # I.7.29 — the connected components for the discrete fiber topology
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.AlgebraicTopology.CircleSuspension

open ANNS.CousinData ANNS.CousinData.Flat

variable (θ : ℝ) (z : ℂ)

theorem continuous_curve : Continuous (curve θ z) :=
  (dglue_quotient θ).continuous.comp (continuous_id.prodMk continuous_const)

theorem open_curve : IsOpenMap (curve θ z) :=
  (IsLocalHomeomorph.of_comp
    (show IsLocalHomeomorph (proj θ ∘ curve θ z) by
      rw [curve_over]; exact circleCover_covering.isLocalHomeomorph)
    (covering θ).isLocalHomeomorph (continuous_curve θ z)).isOpenMap

theorem range_closed : IsClosed (range (curve θ z)) := by
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨⟨s,w⟩,rfl⟩ := (dglue_quotient θ).surjective y
  refine ⟨range (curve θ w.ofTopology),?_,(open_curve _ _).isOpen_range,⟨s,rfl⟩⟩
  rintro _ ⟨t,rfl⟩ ⟨u,hu⟩
  obtain ⟨m,_,hw⟩ := (curve_eq _ _ _ _ _).mp hu
  exact hy ⟨s-m,(curve_eq θ z w.ofTopology (s-m) s).mpr ⟨m,(sub_add_cancel _ _).symm,hw⟩⟩

theorem component : connectedComponent (curve θ z 0) = range (curve θ z) :=
  Subset.antisymm
    (IsClopen.connectedComponent_subset
      ⟨range_closed θ z,(open_curve θ z).isOpen_range⟩ (mem_range_self _))
    ((isPreconnected_range (continuous_curve θ z)).subset_connectedComponent (mem_range_self _))

abbrev Leaf := ↥(connectedComponent (curve θ z 0))

def param : C(ℝ,Leaf θ z) :=
  ⟨codRestrict (curve θ z) _ (fun s ↦ (component θ z).symm ▸ mem_range_self s),
    (continuous_curve θ z).subtype_mk _⟩

theorem param_open : IsOpenMap (param θ z) := (open_curve θ z).codRestrict _

theorem param_quotient : IsQuotientMap (param θ z) := by
  apply (param_open θ z).isQuotientMap (param θ z).continuous
  intro y
  obtain ⟨s,hs⟩ := (show y.val ∈ range (curve θ z) from (component θ z) ▸ y.property)
  exact ⟨s,Subtype.ext hs⟩

abbrev restriction (y : Leaf θ z) : Circle := proj θ y.val

theorem param_over (s : ℝ) : restriction θ z (param θ z s) = circleCover s :=
  congrFun (curve_over θ z) s

theorem param_eq (s t : ℝ) :
    param θ z s = param θ z t ↔
      ∃ m : ℤ, t = s + m ∧ (z = 0 ∨ (orderOf (circleCover θ) : ℤ) ∣ m) := by
  rw [← Subtype.coe_inj]
  change curve θ z s = curve θ z t ↔ _
  rw [curve_eq]
  refine exists_congr fun m ↦ and_congr_right' ?_
  rw [orderOf_dvd_iff_zpow_eq_one,← rotation_fixed_iff]
  exact eq_comm

end ANNS.AlgebraicTopology.CircleSuspension
