module

public import ANNSUedaBridge.FormalTensorShrink
public import ANNSUedaBridge.FormalTensorDivide

/-! # ANNS IV.2.19. Generation of a relation holding only as a germ -/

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

theorem divide_germ (h : IsComplexSpace R) (hj : J.IsCoherent)
    (hm : Coherent M) (e : Framed J B) {s : I → Coherence.Sec M B}
    {r : K → I → Fun R B} (g : Presents s r) (b : p.val ∈ B)
    (a : I → Model.Sec J (J.pre B))
    (z : secGerm J M p b (∑ i, a i • expand J M B (s i)) = 0) :
    ∃ v : K → LocalRing (object J) p, ∀ i, (∑ j, v j * (show LocalRing (object J) p from Model.entry J p (cols b r j i))) =
      scalarGerm J p b (a i) := by
  obtain ⟨C,l,c,w⟩ := zero_shrink b _ z
  obtain ⟨A,j,d,u,k⟩ := controlled_inside h hm (e.cut l) (g.cut l) c
  let q := fun i => shrink J j (shrink J l (a i))
  have t : (∑ i, q i • expand J M A (cutRow j (cutRow l s) i)) = 0 := by
    rw [shrink_sum] at w
    unfold q
    rw [← shrink_sum,w,map_zero]
  obtain ⟨y,o⟩ := divide h hj hm ((e.cut l).cut j) u ((g.cut l).cut j) k q t
  refine ⟨fun t => scalarGerm J p d (y t),fun i => ?_⟩
  have f := congrArg (scalarGerm J p d) (o i)
  simp only [q,map_sum,map_mul,shrink_scalar] at f
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) f
  apply congrArg (scalarGerm J p d (y t) * ·)
  have m := Model.entry_germ J p d ((cutCols j (cutCols l r)) t i)
  have v := congrFun (congrFun ((cols_cut j d (cutCols l r)).trans (cols_cut l (j d) r)) t) i
  exact (congrArg (Model.entry J p) v.symm).trans m


end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
