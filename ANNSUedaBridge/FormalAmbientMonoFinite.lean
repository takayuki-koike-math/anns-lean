module

public import ANNSUedaBridge.FormalAmbientMonoTruncation

/-! # ANNS IV.2.23. Faithfulness on sources annihilating a power of the intrinsic ideal -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalPrinciple.Change.FormalSpace.Support

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence LocRingSpC
open JetStage Tower

variable {R S T : LocRingSpC} {J D : DefiningIdeal R}
    {m n : ℕ}

variable {u v : T ⟶ object J} {x : T.space}

theorem same_base (w : u ≫ inclusionMap J = v ≫ inclusionMap J) (x : T.space) :
    u.val.base x = v.val.base x :=
  Subtype.ext (congrArg (fun a : T ⟶ R => a.val.base x) w)

theorem pull_entry (w : u ≫ inclusionMap J = v ≫ inclusionMap J)
    (x : T.space) (b : LocalRing R (v.val.base x).val) :
    pullAt u (same_base w x) (Model.entry J (v.val.base x) b) =
      pullAt v (x:=x) rfl (Model.entry J (v.val.base x) b) := by
  let p : J.base := v.val.base x
  have t : (inclusionMap J).val.base p = p.val := rfl
  have a := pullAt_comp u (inclusionMap J) (v ≫ inclusionMap J) w
    (same_base w x) t rfl
  have c := pullAt_comp v (inclusionMap J) (v ≫ inclusionMap J) rfl
    (x:=x) rfl t rfl
  have d : pullAt (inclusionMap J) t b = Model.entry J p b := inclusion_stalk J p b
  exact (congrArg (pullAt u (same_base w x)) d.symm).trans
    ((DFunLike.congr_fun (a.trans c.symm) b).trans (congrArg (pullAt v (x:=x) rfl) d))

theorem finite_cancel (r : IsComplexSpace R) (hj : J.IsCoherent)
    (hu : (thick (Intrinsic.ideal (object J)) n).Vanishes u)
    (hv : (thick (Intrinsic.ideal (object J)) n).Vanishes v)
    (w : u ≫ inclusionMap J = v ≫ inclusionMap J) : u = v := by
  refine maps_equal (same_base w) ?_
  intro x
  apply RingHom.ext
  intro a
  obtain ⟨b,hb⟩ := finite_approximation (v.val.base x) a n
  exact (pull_approximation r hj hu (same_base w x) hb.symm).trans
    ((pull_entry w x b).trans (pull_approximation r hj hv (x:=x) rfl hb))

end FormalPrinciple.Change.FormalSpace.Support
end
end ANNS.ChapterIV.JetTopology
