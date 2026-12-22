module

public import ANNSUedaBridge.CycleSolution

/-! # ANNS IV.1.39. Passage to a cover of local solutions preserves the derived class. -/

@[expose] public section
open Set Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
namespace ANNS.ChapterIV.GermCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
set_option Elab.async false
attribute [local instance] has_ext

namespace Cycle
variable {Y : Type} [TopologicalSpace Y]
    {E : Y → Type} [∀ p,AddCommGroup (E p)] {I J : Type}
    {P : Coeff E} {U : I → Opens Y} {V : J → Opens Y}
    {A B W : Opens Y}

namespace Solution
variable {c : Cycle P U} (t : iSup V = ⊤) (b : ∀ j,Solution c (V j))
include t

def changeCover : Cycle P V where
  total := t
  val j k := (b j).difference (b k)
  regular j k := (b j).regular (b k)
  add j k l p hj hk hl := by
    obtain ⟨i,hi⟩ := c.covers p
    rw [difference_eq _ _ _ hj hk i hi,difference_eq _ _ _ hk hl i hi,
        difference_eq _ _ _ hj hl i hi]
    abel

theorem same : (changeCover t b).cohomology = c.cohomology := by
  let T (x : I × J) := U x.1 ⊓ V x.2
  have ht : iSup T = ⊤ := by
    apply top_unique
    intro p _
    obtain ⟨i,hi⟩ := c.covers p
    obtain ⟨j,hj⟩ := (changeCover t b).covers p
    exact Opens.mem_iSup.mpr ⟨(i,j),hi,hj⟩
  let r : Refinement (X := TopCat.of Y) U T := ⟨Prod.fst,fun _ => inf_le_left⟩
  let s : Refinement (X := TopCat.of Y) V T := ⟨Prod.snd,fun _ => inf_le_right⟩
  symm
  apply (c.eq_iff _ ht r s).mpr
  refine ⟨fun x => -(b x.2).get x.1,?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ p h e
  change c.val i k p h.1 e.1 - (b j).difference (b l) p h.2 e.2 =
    -((b l).get k).val ⟨p,e⟩ - -((b j).get i).val ⟨p,h⟩
  rw [difference_eq _ _ _ h.2 e.2 k e.1,(b j).relation i k p h.1 e.1 h.2]
  abel

end Solution
end Cycle

end
end ANNS.ChapterIV.GermCohomology
