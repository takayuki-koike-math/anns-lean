module

public import ANNSUedaBridge.KernelConstant

/-! # ANNS IV.6.11. Gluing coherent families of sections on the full space. -/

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
attribute [local instance] has_ext

namespace Coeff
variable {Y : Type} [TopologicalSpace Y] {E : Y → Type} [∀ p, AddCommGroup (E p)] {I : Type}
    {P : Coeff E} {T : I → Opens Y}

theorem glue_top (ht : iSup T = ⊤) (b : ∀ i,P.group (T i))
    (hb : ∀ i j p (hi : p ∈ T i) (hj : p ∈ T j),
      (b i).val ⟨p,hi⟩ = (b j).val ⟨p,hj⟩) :
    ∃ u : P.group ⊤, ∀ i p (hi : p ∈ T i),
      u.val ⟨p,trivial⟩ = (b i).val ⟨p,hi⟩ := by
  choose k hk using fun p : Y => Opens.mem_iSup.mp (ht.ge (show p ∈ (⊤ : Opens Y) from trivial))
  let u (p : (⊤ : Opens Y)) := (b (k p.val)).val ⟨p.val,hk p.val⟩
  refine ⟨⟨u,?_⟩,fun i p hi => hb (k p) i p (hk p) hi⟩
  apply P.locality
  intro p
  refine ⟨T (k p.val),hk p.val,homOfLE le_top,?_⟩
  have e : (fun q : T (k p.val) => u ⟨q.val,trivial⟩) = (b (k p.val)).val :=
    funext (fun q => hb _ _ q.val (hk q.val) q.property)
  exact e.symm ▸ (show P.pred (b (k p.val)).val from (b (k p.val)).property)

end Coeff

end
end ANNS.ChapterIV.GermCohomology
