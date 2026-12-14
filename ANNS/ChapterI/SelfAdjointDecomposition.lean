module

public import ANNS.ChapterI.EllipticClosedRange

/-! # I.8.32–35: the self-adjoint closed-range decomposition

Self-adjointness here is equality with the actual von Neumann adjoint,
including its domain. Formal symmetry is not substituted for that property.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped InnerProductSpace

namespace ANNS.Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem selfAdjoint_range_eq_orthogonal_kernel (T : Map H H)
    (hd : Dense (T.domain : Set H)) (hc : T.IsClosed) (hs : T.adjoint=T)
    (hr : IsClosed (T.toFun.range : Set H)) : T.toFun.range=T.kerᗮ := by
  rw [orthogonal_ker T hd hc,hs]
  exact SetLike.coe_injective hr.closure_eq.symm

theorem selfAdjoint_decomposition (T : Map H H)
    (hd : Dense (T.domain : Set H)) (hc : T.IsClosed) (hs : T.adjoint=T)
    (hr : IsClosed (T.toFun.range : Set H)) (y : H) :
    ∃ k ∈ T.ker,∃ r ∈ T.toFun.range,k+r=y := by
  let : CompleteSpace T.ker := (isClosed_ker T hc).completeSpace_coe
  rw [selfAdjoint_range_eq_orthogonal_kernel T hd hc hs hr]
  obtain ⟨k,hk,r,hr,hkr⟩ := T.ker.exists_add_mem_mem_orthogonal y
  exact ⟨k,hk,r,hr,hkr.symm⟩

theorem selfAdjoint_components_unique (T : Map H H)
    (hd : Dense (T.domain : Set H)) (hs : T.adjoint=T)
    {k k' r r' : H} (hk : k ∈ T.ker) (hk' : k' ∈ T.ker)
    (hr : r ∈ T.toFun.range) (hr' : r' ∈ T.toFun.range) (he : k+r=k'+r') :
    k=k' ∧ r=r' := by
  have ho : T.ker=T.toFun.rangeᗮ := by simpa only [hs] using ker_adjoint T hd
  have hkr : k-k'=r'-r := by
    calc
      _=(k+r)-(k'+r')+(r'-r) := by abel
      _=_ := by rw [he,sub_self,zero_add]
  have hkdiff : k-k' ∈ T.toFun.rangeᗮ := ho ▸ T.ker.sub_mem hk hk'
  have hrdiff : k-k' ∈ T.toFun.range := hkr.symm ▸ T.toFun.range.sub_mem hr' hr
  have hz : k-k'=0 := (inner_self_eq_zero (𝕜 := ℂ)).mp
    ((T.toFun.range.mem_orthogonal (k-k')).mp hkdiff (k-k') hrdiff)
  have hkk := sub_eq_zero.mp hz
  exact ⟨hkk,add_left_cancel (by simpa only [hkk] using he)⟩

end ANNS.Operator

namespace ANNS.EllipticEstimate

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem selfAdjoint_decomposition (j P : V →L[ℂ] H) (hj : Injective j)
    (hc : IsCompactOperator j) {C : ℝ} (hC : 0 ≤ C) (hest : Estimate j P C)
    (hd : Dense ((realization j P).domain : Set H))
    (hs : (realization j P).adjoint=realization j P) (y : H) :
    ∃ k ∈ ambientKernel j P,∃ r ∈ P.range,k+r=y := by
  have hr : IsClosed ((realization j P).toFun.range : Set H) := by
    rw [realization_range j P hj]
    exact range_closed j P hj hc hC hest
  simpa only [realization_kernel j P hj,realization_range j P hj] using
    Operator.selfAdjoint_decomposition (realization j P) hd (realization_closed j P hj hC hest) hs hr y

end ANNS.EllipticEstimate
