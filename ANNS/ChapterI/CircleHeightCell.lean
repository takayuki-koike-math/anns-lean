module

public import ANNS.ChapterI.CircleHeightCritical

/-! # I.8.9. Attaching both ends of the closed 1-cell to the minimum -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.CircleHeight

def punctured := {x ∈ circle | x ≠ south}

theorem antipodal {x : ℝ × ℝ} (hx : x ∈ circle) : -x ∈ circle := by
  change (-x.1)^2+(-x.2)^2=1
  rw [neg_sq,neg_sq]
  exact hx

def flipOpen : sublevel 1 ≃ₜ punctured where
  toFun x := ⟨-x.val,antipodal x.property.1,fun h ↦ by
    have he := congrArg Prod.snd h
    change -x.val.2 = -1 at he
    linarith [x.property.2]⟩
  invFun y := ⟨-y.val,antipodal y.property.1,by
    change -y.val.2 < 1
    have hb := (bounds y.property.1).1
    by_contra! h
    have he : y.val.2 = -1 := by linarith
    rcases pole y.property.1 (Or.inr he) with e|e
    · exact y.property.2 e
    · norm_num [e,north] at he⟩
  left_inv x := Subtype.ext (neg_neg x.val)
  right_inv y := Subtype.ext (neg_neg y.val)
  continuous_toFun := continuous_subtypeVal.neg.subtype_mk _
  continuous_invFun := continuous_subtypeVal.neg.subtype_mk _

theorem width_one : width 1 = 1 := by norm_num [width]

def openCell : Ioo (-1:ℝ) 1 ≃ₜ punctured :=
  (Homeomorph.setCongr (show Ioo (-1:ℝ) 1 = Ioo (-width 1) (width 1) by rw [width_one])).trans
    ((interval 1 le_rfl).symm.trans flipOpen)

def attach (t : Icc (-1:ℝ) 1) : circle :=
  ⟨-arc t.val,antipodal (arc_mem (by nlinarith [t.property.1,t.property.2]))⟩

theorem endpoints : attach ⟨-1,by simp⟩ = ⟨south,by norm_num [south,circle]⟩ ∧
    attach ⟨1,by simp⟩ = ⟨south,by norm_num [south,circle]⟩ := by
  constructor <;> apply Subtype.ext <;> norm_num [attach,arc,south,Prod.ext_iff]

theorem attach_interior (t : Ioo (-1:ℝ) 1) :
    (attach ⟨t.val,⟨t.property.1.le,t.property.2.le⟩⟩).val = (openCell t).val := rfl

theorem attach_quotient : IsQuotientMap attach := by
  refine IsQuotientMap.of_surjective_continuous ?_ ((continuous_arc.comp continuous_subtypeVal).neg.subtype_mk _)
  intro x
  by_cases h : x.val = south
  · exact ⟨_,endpoints.1.trans (Subtype.ext h.symm)⟩
  · obtain ⟨t,ht⟩ := openCell.surjective ⟨x.val,x.property,h⟩
    exact ⟨_,Subtype.ext ((attach_interior t).trans (congrArg Subtype.val ht))⟩

end ANNS.CircleHeight
