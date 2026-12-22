module

public import ANNSUedaBridge.GermClasses

/-! # ANNS IV.6.8. Every class is represented by a pointwise cocycle, without separation hypotheses. -/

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
variable {Y : Type} [TopologicalSpace Y]
    {E B : Y → Type} [∀ p, AddCommGroup (E p)] [∀ p, AddCommGroup (B p)]
    {I J K : Type}

namespace Cycle
variable {P : Coeff E} {U : I → Opens Y}

def ofClosed (a : A P.sheaf U 1) (ha : d P.sheaf U 1 a = 0) (ht : iSup U = ⊤) :
    Cycle P U where
  total := ht
  val i j p hi hj := (edge P.sheaf.obj U a i j inf_le_left inf_le_right).val ⟨p,hi,hj⟩
  regular i j := (edge P.sheaf.obj U a i j inf_le_left inf_le_right).property
  add i j k p hi hj hk := by
    let W := U i ⊓ U j ⊓ U k
    have fi : W ≤ U i := inf_le_left.trans inf_le_left
    have fj : W ≤ U j := inf_le_left.trans inf_le_right
    have fk : W ≤ U k := inf_le_right
    have e := delta_one P.sheaf.obj U a i j k fi fj fk
    unfold d at ha
    rw [ha] at e
    have hz : (0 : OrderedCech.S P.sheaf.obj W) = _ := (map_zero _).symm.trans e
    have eq : edge P.sheaf.obj U a i j fi fj + edge P.sheaf.obj U a j k fj fk =
        edge P.sheaf.obj U a i k fi fk := sub_eq_zero.mp (by rw [hz]; abel)
    exact congrArg (fun f : P.group W => f.val ⟨p,⟨hi,hj⟩,hk⟩) eq

theorem edges_ofClosed (a : A P.sheaf U 1) (ha : d P.sheaf U 1 a = 0) (ht : iSup U = ⊤) :
    (ofClosed a ha ht).edges = a := by
  funext t
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] :=
    ⟨t 0,t 1,by funext k; fin_cases k <;> rfl⟩
  rfl

/-- No paracompactness is needed in degree one. -/
theorem represents (x : P.HOne) : ∃ (I : Type) (U : I → Opens Y) (c : Cycle P U),
    c.cohomology = x := by
  obtain ⟨T,V,a,h,ht,rfl⟩ := class_rep x
  refine ⟨T,V,ofClosed a h ht,?_⟩
  exact congrArg (kappa P.sheaf 1 ht) (cl_eq_mk _ _ _ _ (edges_ofClosed a h ht))

end Cycle

end
end ANNS.ChapterIV.GermCohomology
