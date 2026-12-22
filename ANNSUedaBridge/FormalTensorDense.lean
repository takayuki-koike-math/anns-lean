module

public import ANNSUedaBridge.FormalTensorApproximate

/-! # ANNS IV.2.19. Analytic relations approximate formal relations to any order on one open -/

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

open scoped Pointwise

variable {s : I → Coherence.Sec M B} {r : K → I → Fun R B}
    {a : I → Tower.Limit (J.onOpen B)}

omit [Fintype I] [Fintype K] [Fintype T] in
theorem cols_sum (b : x ∈ B) (r : K → I → Fun R B) (t : T → I → Fun R B) :
    cols b (Sum.elim r t) = Sum.elim (cols b r) (cols b t) := by
  funext k
  cases k <;> rfl

theorem analytic_relation (h : IsComplexSpace R) (hm : Coherent M) (e : Framed J B)
    (u : SteinOpen (ThickModel.functions h) B) (g : Presents s r)
    (z : (∑ i, OpenTower.realize J B (a i) • expand J M B (s i)) = 0) (n : ℕ) :
    ∃ v ∈ Submodule.span (Fun R B) (Set.range r), Matches a n v := by
  obtain ⟨w,f⟩ := matches_all a
  obtain ⟨T,t,d,c,l⟩ := e.free I n
  have b : w n ∈ Submodule.span (Fun R B) (Set.range (Sum.elim r d)) := by
    apply matrix_solve h u
    intro x q
    rw [cols_sum,span_sum,← g x q,← c x q]
    exact formal_kernel h hm z f q n
  rw [span_sum] at b
  obtain ⟨v,hv,y,hy,j⟩ := Submodule.mem_sup.mp b
  refine ⟨v,hv,(f n).adjust ?_⟩
  rw [← j,add_sub_cancel_left]
  exact l hy

omit [Fintype I] in
theorem coord_span (b : x ∈ B) {v : I → Fun R B}
    (e : v ∈ Submodule.span (Fun R B) (Set.range r)) :
    coord b v ∈ Submodule.span (LocalRing R x) (Set.range (cols b r)) := by
  rw [← range_linMap] at e ⊢
  obtain ⟨y,rfl⟩ := e
  exact ⟨_,(coord_sum b r y).symm⟩

theorem relation_difference (h : IsComplexSpace R) (e : Framed J B)
    (u : SteinOpen (ThickModel.functions h) B) (g : Presents s r)
    (d : ∀ x (b : x ∈ B), Induces (J.atPoint x) (LinearMap.ker (equation b s)) m n)
    {v : I → Fun R B} (t : v ∈ Submodule.span (Fun R B) (Set.range r))
    (q : v ∈ part (J.onOpen B) (I → Fun R B) m) :
    v ∈ J.onOpen B ^ (n+1) • Submodule.span (Fun R B) (Set.range r) := by
  obtain ⟨k,f,w,l⟩ := e.powers n
  apply Submodule.smul_mono_left l
  rw [Powers.products]
  apply matrix_solve h u v (grid f r)
  intro x b
  rw [grid_span,← w x b,← g x b]
  exact d x b ⟨coord_part b q,(g x b).ge (coord_span b t)⟩


end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
