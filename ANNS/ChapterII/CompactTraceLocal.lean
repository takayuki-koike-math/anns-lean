module

public import ANNS.ChapterII.CompactTraceSections
public import ANNS.ChapterII.CompactTraceShrink

/-! # II.3.115. Local lifts of sections and vanishing near a trace

No compactness or separation is needed in this stage. The stalk isomorphism
controls both existence and equality of ambient representatives.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.Trace

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}

open TopCat.Presheaf

variable {Z : Set X} {F : AbSheaf X} {W : Opens (TopCat.of Z)}

def CanLift (Z : Set X) (F : AbSheaf X) {W : Opens (TopCat.of Z)}
    (s : S (inv Z F).obj W) (U : Opens X) : Prop :=
  ∃ h : tr Z U ≤ W, ∃ t : S F.obj U, onSec Z F U t = res (inv Z F).obj h s

theorem canLift_bot (s : S (inv Z F).obj W) : CanLift Z F s ⊥ := by
  refine ⟨show tr Z ⊥ ≤ W from bot_le,0,?_⟩
  apply section_ext (inv Z F) (tr Z ⊥)
  intro z hz
  exact False.elim hz

theorem local_lift (s : S (inv Z F).obj W) (z : Z) (hz : z ∈ W) :
    ∃ U : Opens X, z.val ∈ U ∧ CanLift Z F s U := by
  obtain ⟨a,ha⟩ := ((ConcreteCategory.isIso_iff_bijective (onStalk Z F z).hom).mp
    inferInstance).2 (germ (inv Z F).obj W z hz s)
  obtain ⟨B,hzB,t,rfl⟩ := exists_germ_eq F.obj a
  rw [onStalk_germ] at ha
  obtain ⟨D,hzD,i,j,he⟩ := germ_eq (inv Z F).obj z hzB hz _ _ ha
  obtain ⟨U,hU,rfl⟩ := extend (Z := Z) (B := B) i.le
  exact ⟨U,hzD,j.le,res F.obj hU t,(onSec_res Z F hU t).trans he⟩

theorem canLift_cover (s : S (inv Z F).obj W) :
    W ≤ ⨆ U : {U : Opens X // CanLift Z F s U}, tr Z U.val := by
  intro z hz
  obtain ⟨U,hzU,hU⟩ := local_lift s z hz
  exact Opens.mem_iSup.mpr ⟨⟨U,hU⟩,hzU⟩

variable {U : Opens X}

theorem local_zero (s : S F.obj U) (hs : onSec Z F U s = 0)
    (z : Z) (hz : z.val ∈ U) :
    ∃ D : Opens X, z.val ∈ D ∧ ∃ h : D ≤ U, res F.obj h s = 0 := by
  have he : germ F.obj U z.val hz s = germ F.obj U z.val hz 0 := by
    apply ((ConcreteCategory.isIso_iff_bijective (onStalk Z F z).hom).mp inferInstance).1
    rw [onStalk_germ,onStalk_germ,hs,map_zero (onSec Z F U)]
  obtain ⟨D,hd,i,j,e⟩ := germ_eq F.obj z.val hz hz _ _ he
  exact ⟨D,hd,i.le,e.trans (map_zero _)⟩

theorem zero_near_trace (s : S F.obj U) (hs : onSec Z F U s = 0) :
    ∃ D : Opens X, tr Z U ≤ tr Z D ∧ ∃ h : D ≤ U, res F.obj h s = 0 := by
  let I := {D : Opens X // ∃ h : D ≤ U, res F.obj h s = 0}
  let V : I → Opens X := Subtype.val
  have h : iSup V ≤ U := iSup_le fun i ↦ i.property.choose
  refine ⟨iSup V,?_,h,?_⟩
  · intro z hz
    obtain ⟨D,hd,he⟩ := local_zero s hs z hz
    exact Opens.mem_iSup.mpr ⟨⟨D,he⟩,hd⟩
  · apply section_ext F (iSup V)
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    obtain ⟨hl,he⟩ := i.property
    have e : res F.obj (le_iSup V i) (res F.obj h s) = res F.obj (le_iSup V i) 0 := by
      rw [res_res,map_zero]
      exact he
    exact germ_ext F.obj (V i) hi (homOfLE (le_iSup V i)) (homOfLE (le_iSup V i)) e

end ANNS.ChapterII.OrderedCech.Comparison.Trace
