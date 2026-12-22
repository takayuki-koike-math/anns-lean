module

public import ANNSUedaBridge.FormalTensorGerm
public import ANNSUedaBridge.FormalTensorTarget

/-! # ANNS IV.2.19. Equations among finitely many analytic germs after completion -/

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

theorem relation_at (h : IsComplexSpace R) (hj : J.IsCoherent)
    (hm : Coherent M) (e : Framed J B) {s : I → Coherence.Sec M B}
    {r : K → I → Fun R B} (g : Presents s r) (b : p.val ∈ B)
    (a : I → LocalRing (object J) p)
    (z : (∑ i, a i • expanded J M p (vals b s i)) = 0) :
    ∃ v : K → LocalRing (object J) p, ∀ i, (∑ j, v j * entryAt J p (cols b r j i)) = a i := by
  obtain ⟨A,l,j,c,u⟩ := scalar_at b a
  have d : secGerm J M p l (∑ i, c i • expand J M A (cutRow j s i)) = 0 := by
    rw [germ_sum,vals_cut]
    simp only [u,z]
  obtain ⟨v,f⟩ := divide_germ h hj hm (e.cut j) (g.cut j) l c d
  refine ⟨v,fun i => ?_⟩
  have t := f i
  rw [cols_cut] at t
  exact t.trans (u i)

theorem syzygies (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (p : J.base) (s : I → At M p.val) (a : I → LocalRing (object J) p)
    (z : (∑ i, a i • expanded J M p (s i)) = 0) :
    ∃ (K : Type) (_ : Fintype K) (r : K → I → LocalRing R p.val)
      (v : K → LocalRing (object J) p),
      (∀ k, (∑ i, r k i • s i) = 0) ∧ ∀ i, (∑ k, v k * entryAt J p (r k i)) = a i := by
  obtain ⟨B,b,e⟩ := frame_at hj p.val
  obtain ⟨A,l,j,t,rfl⟩ := tuple_at (M:=M) b s
  obtain ⟨C,w,c,K,k,r,d⟩ := relations hm t l
  have g : Presents (cutRow w t) r := by
    intro y v
    rw [equation_cut,d y v]
  obtain ⟨v,u⟩ := relation_at h hj hm (e.cut (w.trans j)) g c a (by rwa [vals_cut])
  refine ⟨K,k,cols c r,v,?_,u⟩
  intro i
  exact LinearMap.mem_ker.mp ((d p.val c).ge (Submodule.subset_span (mem_range_self i)))


end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
