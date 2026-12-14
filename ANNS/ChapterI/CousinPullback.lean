module

public import ANNS.ChapterI.DiscreteCousin

/-! # Actual pullback of continuous and flat Cousin data

Transitions are literally composed with the given continuous map.
Flatness is preserved by the actual continuous maps of overlap subspaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set

namespace ANNS.CousinData.Cocycle

variable {ι X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Group G] [TopologicalSpace G] (c : Cocycle ι X G) (f : C(Y,X))

def pullback : Cocycle ι Y G where
  U i := f ⁻¹' c.U i
  isOpen_U i := (c.isOpen_U i).preimage f.continuous
  cover y := c.cover (f y)
  transition i j y := c.transition i j (f y)
  continuousOn_transition i j := (c.continuousOn_transition i j).comp f.continuous.continuousOn
    (fun _ h ↦ h)
  cocycle i j k y hi hj hk := c.cocycle i j k (f y) hi hj hk

theorem pullback_transition (i j : ι) (y : Y) :
    (c.pullback f).transition i j y=c.transition i j (f y) := rfl

theorem pullback_isFlat (hc : c.IsFlat) : (c.pullback f).IsFlat := by
  intro i j
  let g : ↥((c.pullback f).U i ∩ (c.pullback f).U j) → ↥(c.U i ∩ c.U j) :=
    fun y ↦ ⟨f y.val,y.property⟩
  have hg : Continuous g := (f.continuous.comp continuous_subtypeVal).subtype_mk _
  exact (hc i j).comp_continuous hg

end ANNS.CousinData.Cocycle
