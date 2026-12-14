module

public import ANNS.ChapterI.EllipticComplement

/-! # Closed range from the elliptic estimate and compact inclusion

Finite-dimensionality of the kernel supplies the ambient orthogonal
projection. Subtracting its lift gives a preimage in the kernel complement,
where the proved strong estimate makes the range closed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped InnerProductSpace

namespace ANNS.EllipticEstimate

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace V]

theorem finiteDimensional_ambientKernel (j P : V →L[ℂ] H)
    (hc : IsCompactOperator j) {C : ℝ} (hC : 0 ≤ C) (hest : Estimate j P C) :
    FiniteDimensional ℂ (ambientKernel j P) := by
  let : FiniteDimensional ℂ P.ker := finiteDimensional_kernel j P hc hC hest
  exact Module.Finite.map _ _

theorem exists_complement_preimage (j P : V →L[ℂ] H)
    (hc : IsCompactOperator j) {C : ℝ} (hC : 0 ≤ C) (hest : Estimate j P C) (v : V) :
    ∃ w : complement j P,P w.val=P v := by
  let : FiniteDimensional ℂ (ambientKernel j P) := finiteDimensional_ambientKernel j P hc hC hest
  obtain ⟨k,hk,r,hr,hkr⟩ := (ambientKernel j P).exists_add_mem_mem_orthogonal (j v)
  obtain ⟨u,hu,huk⟩ := hk
  change j u=k at huk
  have hm : v-u ∈ complement j P := by
    change j (v-u) ∈ (ambientKernel j P)ᗮ
    rw [map_sub,huk,hkr]
    simpa only [add_sub_cancel_left] using hr
  refine ⟨⟨v-u,hm⟩,?_⟩
  change P (v-u)=P v
  rw [map_sub,show P u=0 from hu,sub_zero]

theorem range_complement_eq (j P : V →L[ℂ] H)
    (hc : IsCompactOperator j) {C : ℝ} (hC : 0 ≤ C) (hest : Estimate j P C) :
    (P.comp (complement j P).subtypeL).range=P.range := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact ⟨v.val,rfl⟩
  · rintro _ ⟨v,rfl⟩
    exact exists_complement_preimage j P hc hC hest v

theorem range_closed (j P : V →L[ℂ] H) (hj : Injective j)
    (hc : IsCompactOperator j) {C : ℝ} (hC : 0 ≤ C) (hest : Estimate j P C) :
    IsClosed (P.range : Set H) := by
  let S := complement j P
  let : CompleteSpace S := (complement_closed j P).completeSpace_coe
  obtain ⟨D,hD,hb⟩ := complement_coercive j P hj hc hC hest
  have ha : AntilipschitzWith ⟨D,hD.le⟩ (P.comp S.subtypeL) :=
    (P.comp S.subtypeL).antilipschitz_of_bound (fun v ↦ hb v.val v.property)
  rw [← range_complement_eq j P hc hC hest]
  exact ha.isClosed_range (P.comp S.subtypeL).uniformContinuous

omit [CompleteSpace V] in
theorem realization_lift (j P : V →L[ℂ] H) (hj : Injective j)
    (u : (realization j P).domain) : ∃ v : V,j v=u.val ∧ P v=realization j P u := by
  have h := (realization j P).mem_graph u
  rw [realization_graph j P hj] at h
  obtain ⟨v,hv⟩ := h
  exact ⟨v,congrArg Prod.fst hv,congrArg Prod.snd hv⟩

omit [CompleteSpace V] in
theorem realization_range (j P : V →L[ℂ] H) (hj : Injective j) :
    (realization j P).toFun.range=P.range := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    obtain ⟨v,_,hv⟩ := realization_lift j P hj u
    exact ⟨v,hv⟩
  · rintro _ ⟨v,rfl⟩
    have h : (j v,P v) ∈ (realization j P).graph := by
      rw [realization_graph j P hj]
      exact ⟨v,rfl⟩
    obtain ⟨u,_,hu⟩ := (realization j P).mem_graph_iff.mp h
    exact ⟨u,hu⟩

omit [CompleteSpace V] in
theorem realization_kernel (j P : V →L[ℂ] H) (hj : Injective j) :
    (realization j P).ker=ambientKernel j P := by
  ext x
  constructor
  · intro hx
    obtain ⟨u,hxu,hu⟩ := LinearPMap.mem_ker_iff.mp hx
    obtain ⟨v,hv,hPv⟩ := realization_lift j P hj u
    exact ⟨v,hPv.trans hu,hv.trans hxu.symm⟩
  · rintro ⟨v,hv,hvx⟩
    have h : (x,0) ∈ (realization j P).graph := by
      rw [realization_graph j P hj]
      exact ⟨v,Prod.ext hvx hv⟩
    obtain ⟨u,hu,huP⟩ := (realization j P).mem_graph_iff.mp h
    exact LinearPMap.mem_ker_iff.mpr ⟨u,hu.symm,huP⟩

end ANNS.EllipticEstimate
