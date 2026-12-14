module

public import ANNS.ChapterI.SelfAdjointDecomposition

/-! # Passing the Hilbert decomposition to regular vectors (I.8.31–32)

The regularity assumption is stated exactly: if an operator value is regular,
its domain vector is regular. This proves equality of kernels, equality of
ranges on regular vectors, closedness in the stronger regular topology, and
the direct-sum decomposition. The PDE regularity theorem itself is not proved
by this abstract interface.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped InnerProductSpace

namespace ANNS.RegularOperator

variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup S] [Module ℂ S] [TopologicalSpace S]
    (T : Operator.Map H H) (i : S →L[ℂ] H) (Q : S →ₗ[ℂ] S)
    (hi : Injective i) (hdom : ∀ s,i s ∈ T.domain)
    (hcomp : ∀ s,T ⟨i s,hdom s⟩=i (Q s))
    (hreg : ∀ u : T.domain,T u ∈ i.range → u.val ∈ i.range)

include hi hdom hcomp hreg in
theorem mem_range_iff (s : S) : s ∈ Q.range ↔ i s ∈ T.toFun.range := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨⟨i v,hdom v⟩,hcomp v⟩
  · rintro ⟨u,hu⟩
    have hTu : T u ∈ i.range := ⟨s,hu.symm⟩
    obtain ⟨v,hv⟩ := hreg u hTu
    change i v=u.val at hv
    have he : (⟨i v,hdom v⟩ : T.domain)=u := Subtype.ext hv
    exact ⟨v,hi ((hcomp v).symm.trans (he.symm ▸ hu))⟩

include hi hdom hcomp hreg in
theorem kernel_map : Q.ker.map i.toLinearMap=T.ker := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    apply LinearPMap.mem_ker_iff.mpr
    refine ⟨⟨i v,hdom v⟩,rfl,?_⟩
    rw [hcomp,show Q v=0 from hv,i.map_zero]
  · intro x hx
    obtain ⟨u,hxu,hu⟩ := LinearPMap.mem_ker_iff.mp hx
    have hTu : T u ∈ i.range := ⟨0,i.map_zero.trans hu.symm⟩
    obtain ⟨v,hv⟩ := hreg u hTu
    change i v=u.val at hv
    have he : (⟨i v,hdom v⟩ : T.domain)=u := Subtype.ext hv
    have hQv : Q v=0 := hi (by rw [← hcomp,he,hu,i.map_zero])
    exact ⟨v,hQv,hv.trans hxu.symm⟩

include hi hdom hcomp hreg in
theorem range_closed (hr : IsClosed (T.toFun.range : Set H)) : IsClosed (Q.range : Set S) := by
  have he : (Q.range : Set S)=i ⁻¹' (T.toFun.range : Set H) :=
    Set.ext (mem_range_iff T i Q hi hdom hcomp hreg)
  rw [he]
  exact hr.preimage i.continuous

include hi hdom hcomp hreg in
theorem decomposition [CompleteSpace H] (hd : Dense (T.domain : Set H))
    (hc : T.IsClosed) (hs : T.adjoint=T) (hr : IsClosed (T.toFun.range : Set H)) (s : S) :
    ∃ k ∈ Q.ker,∃ r ∈ Q.range,k+r=s := by
  obtain ⟨k,hk,r,hrange,hkr⟩ := Operator.selfAdjoint_decomposition T hd hc hs hr (i s)
  rw [← kernel_map T i Q hi hdom hcomp hreg] at hk
  obtain ⟨a,ha,hia⟩ := hk
  change i a=k at hia
  have hsra : i (s-a)=r := by rw [map_sub,hia,← hkr]; abel
  have hsa : s-a ∈ Q.range :=
    (mem_range_iff T i Q hi hdom hcomp hreg (s-a)).mpr (hsra.symm ▸ hrange)
  exact ⟨a,ha,s-a,hsa,by abel⟩

include hdom hcomp in
theorem components_orthogonal [CompleteSpace H] (hd : Dense (T.domain : Set H))
    (hs : T.adjoint=T) {k r : S} (hk : k ∈ Q.ker) (hr : r ∈ Q.range) :
    inner ℂ (i k) (i r)=0 := by
  have hkT : i k ∈ T.ker := LinearPMap.mem_ker_iff.mpr
    ⟨⟨i k,hdom k⟩,rfl,by rw [hcomp,show Q k=0 from hk,i.map_zero]⟩
  rw [← hs,Operator.ker_adjoint T hd] at hkT
  obtain ⟨v,rfl⟩ := hr
  exact (T.toFun.range.mem_orthogonal' (i k)).mp hkT (i (Q v)) ⟨⟨i v,hdom v⟩,hcomp v⟩

end ANNS.RegularOperator
