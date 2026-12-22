module

public import ANNSUedaBridge.RossiUnit

/-! # ANNS IV.6.15. Pointwise calculation of the first two coboundaries -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Opposite
open ANNS.ChapterII Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ComplexGeometry AnalyticGeometry
namespace RossiTest
attribute [local instance] has_ext
variable {R : LocRingSpC} {I : Type} {B : I → Opens R.space} {U V : Opens R.space}

theorem delta_pt (b : A (O R) B 0) (t : Fin 2 → I)
    (p : meet (X := TopCat.of R.space) B t) :
    R.value p (d (O R) B 0 b t) =
      R.value (U := B (t 1)) ⟨p.val,p.property 1⟩ (vertex b (t 1)) -
      R.value (U := B (t 0)) ⟨p.val,p.property 0⟩ (vertex b (t 0)) := by
  unfold d
  rw [coboundary_apply,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul]
  change R.value p (res (O R).obj _ (b (t ∘ (0 : Fin 2).succAbove)) +
    -res (O R).obj _ (b (t ∘ (1 : Fin 2).succAbove))) = _
  rw [map_add,map_neg,cut,cut,vertex_pt,vertex_pt,sub_eq_add_neg]
  rfl

theorem next_pt (a : A (O R) B 1) (t : Fin 3 → I)
    (p : meet (X := TopCat.of R.space) B t) :
    R.value p (d (O R) B 1 a t) =
      R.value (U:=meet B (t ∘ (0 : Fin 3).succAbove)) ⟨p.val,fun _ => p.property _⟩
        (a (t ∘ (0 : Fin 3).succAbove)) -
      R.value (U:=meet B (t ∘ (1 : Fin 3).succAbove)) ⟨p.val,fun _ => p.property _⟩
        (a (t ∘ (1 : Fin 3).succAbove)) +
      R.value (U:=meet B (t ∘ (2 : Fin 3).succAbove)) ⟨p.val,fun _ => p.property _⟩
        (a (t ∘ (2 : Fin 3).succAbove)) := by
  unfold d
  rw [coboundary_apply,Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 from rfl,pow_zero,pow_one,
    neg_one_sq,one_smul,neg_smul]
  change R.value p (res (O R).obj _ (a (t ∘ (0 : Fin 3).succAbove)) +
    -res (O R).obj _ (a (t ∘ (1 : Fin 3).succAbove)) +
    res (O R).obj _ (a (t ∘ (2 : Fin 3).succAbove))) = _
  rw [map_add,map_add,map_neg,cut,cut,cut,sub_eq_add_neg]

end RossiTest
end
end ANNS.ChapterIV.JetTopology
