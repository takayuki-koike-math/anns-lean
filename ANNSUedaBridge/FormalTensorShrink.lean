module

public import ANNSUedaBridge.FormalTensorRepresent

/-! # ANNS IV.2.19. Shrinking a row and a germ equation on the support -/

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

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

namespace Division
open Oka.Grauert Oka.Stein
variable {I K T : Type} [Fintype I] [Fintype K] [Fintype T]

abbrev subOpen (J : DefiningIdeal R) (j : A ≤ B) : J.pre A ≤ J.pre B :=
  fun _ v => j v

abbrev shrink (J : DefiningIdeal R) (j : A ≤ B) :=
  Model.restrict J (homOfLE (subOpen J j))

abbrev shrinkVector (J : DefiningIdeal R) (M : Sh R) (j : A ≤ B) :=
  restrict J M (homOfLE (subOpen J j))

theorem shrink_scalar (j : A ≤ B) (a : p.val ∈ A) (t : Model.Sec J (J.pre B)) :
    scalarGerm J p a (shrink J j t) = scalarGerm J p (j a) t :=
  germAt_res (R:=object J) (x:=p) (subOpen J j) a t

theorem shrink_vector (j : A ≤ B) (a : p.val ∈ A) (t : Vectors J M (J.pre B)) :
    secGerm J M p a (shrinkVector J M j t) = secGerm J M p (j a) t :=
  atGerm_cut (R:=object J) (x:=p) (M:=sheaf J M) (subOpen J j) a t

theorem shrink_sum (j : A ≤ B) (s : I → Coherence.Sec M B) (v : I → Model.Sec J (J.pre B)) :
    shrinkVector J M j (∑ i, v i • expand J M B (s i)) =
      ∑ i, shrink J j (v i) • expand J M A (cutRow j s i) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cutRow,expand_cut]
  rfl

theorem zero_shrink (b : p.val ∈ B) (t : Vectors J M (J.pre B))
    (z : secGerm J M p b t = 0) :
    ∃ (A : Opens R.space) (j : A ≤ B), p.val ∈ A ∧ shrinkVector J M j t = 0 := by
  have e : secGerm J M p b t = secGerm J M p b 0 := z.trans (map_zero _).symm
  obtain ⟨W,w,i,l,q⟩ := agree_near (M:=sheaf J M) (U:=J.pre B) (V:=J.pre B) (x:=p) b b t 0 e
  obtain ⟨A,a,j,v⟩ := formal_inside b w
  change restrict J M (homOfLE i) t = restrict J M (homOfLE l) 0 at q
  rw [map_zero] at q
  exact ⟨A,j,a,(congrArg (restrict J M (homOfLE v)) q).trans (map_zero _)⟩

theorem scalar_at (b : p.val ∈ B) (z : I → LocalRing (object J) p) :
    ∃ (A : Opens R.space) (a : p.val ∈ A) (_ : A ≤ B) (v : I → Model.Sec J (J.pre A)),
      ∀ i, scalarGerm J p a (v i) = z i := by
  obtain ⟨W,w,_,v,h⟩ := scalar_tuple_at (R:=object J) (B:=J.pre B) (x:=p) b z
  obtain ⟨A,a,j,k⟩ := formal_inside b w
  refine ⟨A,a,j,fun i => Model.restrict J (homOfLE k) (v i),fun i => ?_⟩
  exact (germAt_res (R:=object J) (x:=p) k a (v i)).trans (congrFun h i)


end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
