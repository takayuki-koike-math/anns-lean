module

public import ANNSUedaBridge.FormalTensorPresentation
public import ANNSUedaBridge.FormalTensorCriterion

/-! # ANNS IV.2.19. Unconditional finite presentation and the use of IV.2.15 for coherence -/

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

open Division

/-- One presentation matrix works throughout a common neighborhood in the
analytic base, and after expansion throughout its inverse image. -/
theorem common_presentation (h : IsComplexSpace R) (hj : J.IsCoherent)
    (hm : Coherent M) (x : R.space) :
    ∃ (U : Opens R.space), x ∈ U ∧ ∃ (I K : Type) (_ : Fintype I) (_ : Fintype K)
      (s : I → Coherence.Sec M U) (r : K → I → Division.Fun R U),
      Spans M s ∧ Presents s r ∧
      Spans (sheaf J M) (U:=J.pre U) (formalRow J s) ∧
      Presents (R:=object J) (M:=sheaf J M) (B:=J.pre U) (formalRow J s) (formalMatrix J r) := by
  obtain ⟨B,b,e⟩ := frame_at hj x
  obtain ⟨A,v,m,t,g⟩ := hm.1 x
  obtain ⟨C,j,c,K,k,r,w⟩ := relations hm t v
  have f : Presents (cutRow j t) r := by
    intro y a
    rw [equation_cut,w y a]
  have i : C ⊓ B ≤ C := inf_le_left
  have l := cut_spans i (cut_spans j g)
  have d := f.cut i
  have u : Framed J (C ⊓ B) := e.cut inf_le_right
  exact ⟨C ⊓ B,⟨c,b⟩,Fin m,K,inferInstance,k,_,_,l,d,expanded_spans h hj hm u l,
    expanded_presents h hj hm u d⟩

theorem locally_presented (h : IsComplexSpace R) (hj : J.IsCoherent)
    (hm : Coherent M) : LocallyPresented (R:=object J) (sheaf J M) := by
  intro p
  obtain ⟨U,b,I,K,t,k,s,r,_,_,g,d⟩ := common_presentation h hj hm p.val
  exact ⟨J.pre U,b,I,K,t,k,formalRow J s,formalMatrix J r,g,d⟩

theorem finite_type (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M) :
    LocallyFinitelyGenerated (sheaf J M) := by
  intro p
  obtain ⟨U,b,I,K,t,k,s,r,g,_⟩ := locally_presented h hj hm p
  exact ⟨U,b,of_finite_family s g⟩

/-- IV.2.19, coherence clause. The only further input is the structural
coherence in IV.2.15 for this particular formal space. -/
theorem coherent (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (hs : CoherentRing (ComplexGeometry.structureSheaf (object J))) : Coherent (sheaf J M) :=
  (locally_presented h hj hm).coherent hs


end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
