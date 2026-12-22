module

public import ANNSUedaBridge.FormalTensorShrink
public import ANNSUedaBridge.FormalTensorPulled
public import ANNSUedaBridge.FormalTensorGenerate

/-! # ANNS IV.2.19. The analytic generators span every completed stalk over the completed ring -/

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

theorem germ_sum (b : p.val ∈ B) (s : I → Coherence.Sec M B)
    (a : I → Model.Sec J (J.pre B)) :
    secGerm J M p b (∑ i, a i • expand J M B (s i)) =
      ∑ i, scalarGerm J p b (a i) • expanded J M p (vals b s i) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [vals,expanded_germ]
  exact atGerm_smul (R:=object J) (M:=sheaf J M) (B:=J.pre B) (x:=p) b (a i)
    (expand J M B (s i))

theorem generate_at (h : IsComplexSpace R) (hj : J.IsCoherent)
    (hm : Coherent M) (e : Framed J B) {s : I → Coherence.Sec M B} (t : Spans M s)
    (b : p.val ∈ B) (z : At (sheaf J M) p) :
    ∃ a : I → LocalRing (object J) p, (∑ i, a i • expanded J M p (vals b s i)) = z := by
  obtain ⟨C,d,j,v,rfl⟩ := vector_at b z
  obtain ⟨A,l,u,k⟩ := ThickModel.atlas h p.val C d
  obtain ⟨a,f⟩ := generate h hj k hm (e.cut (l.trans j)) (cut_spans (l.trans j) t)
    (shrinkVector J M l v)
  have r := congrArg (secGerm J M p u) f
  rw [germ_sum,vals_cut,shrink_vector] at r
  exact ⟨fun i => scalarGerm J p u (a i),r⟩

theorem expanded_span (h : IsComplexSpace R) (hj : J.IsCoherent)
    (hm : Coherent M) (p : J.base) (z : At (sheaf J M) p) :
    ∃ (I : Type) (_ : Fintype I) (a : I → LocalRing (object J) p)
      (s : I → At M p.val), (∑ i, a i • expanded J M p (s i)) = z := by
  obtain ⟨B,b,r,s,g⟩ := hm.1 p.val
  obtain ⟨A,v,k⟩ := frame_at hj p.val
  have j : B ⊓ A ≤ B := inf_le_left
  have w : p.val ∈ B ⊓ A := ⟨b,v⟩
  obtain ⟨a,e⟩ := generate_at h hj hm (k.cut inf_le_right) (cut_spans j g) w z
  exact ⟨Fin r,inferInstance,a,_,e⟩

theorem expanded_spans (h : IsComplexSpace R) (hj : J.IsCoherent)
    (hm : Coherent M) (e : Framed J B) {s : I → Coherence.Sec M B} (t : Spans M s) :
    Spans (sheaf J M) (U:=J.pre B) (fun i => expand J M B (s i)) := by
  rw [spans (R:=object J)]
  intro p b z
  obtain ⟨a,k⟩ := generate_at (p:=p) h hj hm e t b z
  refine ⟨a,Eq.trans ?_ k⟩
  exact Finset.sum_congr rfl fun i _ => congrArg (fun w : At (sheaf J M) p => a i • w)
    (expanded_germ J p (B:=B) b (s i)).symm


end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
