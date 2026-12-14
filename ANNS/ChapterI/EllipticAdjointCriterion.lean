module

public import ANNS.ChapterI.EllipticWeakKernel

/-! # Testing only the weak kernel in the von Neumann adjoint criterion

This equivalence isolates the analytic hypothesis in the passage from
formal symmetry to actual equality of the closed operators.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology
open scoped ComplexOrder

namespace ANNS.EllipticEstimate

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j P : V →L[ℂ] H)

variable {S : Type*} (ι : S → V)

theorem selfAdjoint_iff_weakKernel (hj : Injective j) (hd : DenseRange j)
    (hi : DenseRange ι) (hr : IsClosed (P.range : Set H))
    (hs : ∀ f g, inner ℂ (P (ι f)) (j (ι g)) = inner ℂ (j (ι f)) (P (ι g))) :
    (realization j P).adjoint = realization j P ↔
      ∀ y, (∀ f, inner ℂ (P (ι f)) y = 0) → y ∈ range j := by
  have ha := adjoint_graph_on_core j P ι hj hd hi
  constructor
  · intro h y hy
    have ht := (ha y 0).mpr (fun f ↦ (hy f).trans (inner_zero_right _).symm)
    rw [h,realization_graph j P hj] at ht
    obtain ⟨u,hu⟩ := ht
    exact ⟨u,congrArg Prod.fst hu⟩
  · intro hw
    have hS := symmetric_on_core j P ι hi hs
    have hk := weakKernel_eq j P ι hd hS hw
    let : CompleteSpace P.range := hr.completeSpace_coe
    apply LinearPMap.eq_of_eq_graph
    ext ⟨x,y⟩
    rw [ha,realization_graph j P hj]
    constructor
    · intro h
      have h' (u : V) : inner ℂ (P u) x = inner ℂ (j u) y :=
        hi.induction_on (p := fun v ↦ inner ℂ (P v) x = inner ℂ (j v) y) u
          (isClosed_eq (by fun_prop) (by fun_prop)) h
      have hy : y ∈ P.range := by
        rw [← P.range.orthogonal_orthogonal,hk,Submodule.mem_orthogonal]
        rintro _ ⟨u,hu,rfl⟩
        change inner ℂ (j u) y = 0
        rw [← h',show P u = 0 from hu,inner_zero_left]
      obtain ⟨u,rfl⟩ := hy
      have hx : x-j u ∈ P.rangeᗮ := by
        rw [Submodule.mem_orthogonal]
        rintro _ ⟨v,rfl⟩
        rw [inner_sub_right]
        exact sub_eq_zero.mpr ((h' v).trans (hS v u).symm)
      rw [hk] at hx
      obtain ⟨w,hw₀,hw'⟩ := hx
      change j w = x - j u at hw'
      exact ⟨w+u,Prod.ext (by change j (w+u) = x; rw [map_add,hw',sub_add_cancel])
        (by change P (w+u) = P u; rw [map_add,show P w = 0 from hw₀,zero_add])⟩
    · rintro ⟨v,hv⟩ f
      have hx : j v = x := congrArg Prod.fst hv
      have hy : P v = y := congrArg Prod.snd hv
      rw [← hx,← hy,hS]

end ANNS.EllipticEstimate
