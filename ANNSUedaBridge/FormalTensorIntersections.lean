module

public import ANNSUedaBridge.FormalTensorOrder
public import ANNSUedaBridge.FormalTensorRestrict

/-! # ANNS IV.2.19. Intersections of relation modules with powers, locally on the analytic space -/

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

def Presents (s : I → Coherence.Sec M B) (r : K → I → Fun R B) : Prop :=
  ∀ y (v : y ∈ B), LinearMap.ker (equation v s) =
    Submodule.span (LocalRing R y) (Set.range (cols v r))

omit [Fintype K] in
theorem Presents.cut {s : I → Coherence.Sec M B} {r : K → I → Fun R B}
    (e : Presents s r) (i : A ≤ B) : Presents (cutRow i s) (cutCols i r) := by
  intro y v
  rw [equation_cut,cols_cut]
  exact e _ _

/-- At a fixed order, a finite set of generators of the intersection on
a neighborhood comes from analytic relations among the multiplied rows. -/
theorem intersection_near (hm : Coherent M) (e : Framed J B)
    (s : I → Coherence.Sec M B) (b : x ∈ B) (m : ℕ) :
    ∃ (A : Opens R.space) (j : A ≤ B), x ∈ A ∧ ∃ (L : Type) (_ : Fintype L)
      (r : L → I → Fun R A), ∀ y (v : y ∈ A),
        part (J.atPoint y) (I → LocalRing R y) m ⊓ LinearMap.ker (equation (j v) s) =
          Submodule.span (LocalRing R y) (Set.range (cols v r)) := by
  obtain ⟨T,t,d,c,_⟩ := e.free I m
  obtain ⟨A,j,a,L,l,r,w⟩ := relations hm (fun k => ∑ i, d k i • s i) b
  refine ⟨A,j,a,L,l,fun k => linMap (cutCols j d) (r k),?_⟩
  intro y v
  have z := w y v
  rw [← equation_comp] at z
  rw [c y (j v),intersection_span _ _ _ z]
  apply congrArg (Submodule.span _)
  apply congrArg Set.range
  funext k
  exact Eq.trans (congrArg (fun t => linMap t (coord v (r k))) (cols_cut j v d).symm)
    (coord_sum v (cutCols j d) (r k)).symm

theorem induces_near (h : IsComplexSpace R) (hm : Coherent M) (e : Framed J B)
    {s : I → Coherence.Sec M B} {r : K → I → Fun R B} (g : Presents s r)
    (b : x ∈ B) (n : ℕ) :
    ∃ m, n ≤ m ∧ ∀ᶠ y in 𝓝 x, ∀ v : y ∈ B,
      Induces (J.atPoint y) (LinearMap.ker (equation v s)) m n := by
  let := h.noetherian x
  obtain ⟨m,d,t⟩ := induction_order (J.atPoint x) (LinearMap.ker (equation b s)) n
  obtain ⟨A,j,a,L,l,u,k⟩ := intersection_near hm e s b m
  obtain ⟨w,f,c,_⟩ := (e.cut j).powers n
  have q (y : R.space) (v : y ∈ A) :
      Induces (J.atPoint y) (LinearMap.ker (equation (j v) s)) m n ↔
        ∀ i, coord v (u i) ∈ Submodule.span (LocalRing R y)
          (Set.range (cols v (grid f (cutCols j r)))) := by
    rw [Induces,k y v,g y (j v),grid_span,c y v,cols_cut,Submodule.span_le]
    exact Set.range_subset_iff
  have z := (q x a).mp t
  refine ⟨m,d,?_⟩
  filter_upwards [A.isOpen.mem_nhds a,eventually_all.mpr (fun i => span_near a (u i)
    (grid f (cutCols j r)) (z i))] with y hy v
  exact fun _ => (q y hy).mpr fun i => v i hy


end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
