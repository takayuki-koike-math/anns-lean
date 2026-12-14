module

public import ANNS.ChapterI.CountableProductImage

/-! # I.8.49–53. Continuous functionals on an algebraic dual presented by Frechet cycles -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.FullTestDuality

variable {I Z : Type*} [AddCommGroup Z] [Module ℂ Z]

/-- A continuous functional on a scalar product depends on finitely many coordinates. -/
theorem product_finite (T : (I → ℂ) →ₗ[ℂ] ℂ) (h : Continuous T) :
    ∃ s : Finset I, ∀ x, (∀ i ∈ s, x i = 0) → T x = 0 := by
  have hv : {x | ‖T x‖ < 1} ∈ 𝓝 0 :=
    h.norm.continuousAt (gt_mem_nhds (by simp))
  rw [nhds_pi,Filter.mem_pi'] at hv
  obtain ⟨s,t,ht,hs⟩ := hv
  refine ⟨s,fun x hx ↦ ?_⟩
  by_contra hn
  have hm : (T x)⁻¹ • x ∈ (s:Set I).pi t := by
    intro i hi
    rw [Pi.smul_apply,hx i hi,smul_zero]
    exact mem_of_mem_nhds (ht i)
  have H : ‖T ((T x)⁻¹ • x)‖ < 1 := hs hm
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hn,norm_one] at H
  exact (lt_irrefl _ H)

/-- A continuous functional on the full algebraic dual with the product
topology comes from evaluation on a single vector. -/
theorem product_eval (b : Module.Basis I ℂ Z)
    (T : (I → ℂ) →ₗ[ℂ] ℂ) (h : Continuous T) :
    ∃ z : Z, ∀ x : I → ℂ, T x = b.constr ℂ x z := by
  classical
  obtain ⟨s,hs⟩ := product_finite T h
  refine ⟨∑ i ∈ s,T (Pi.single i 1) • b i, fun x ↦ ?_⟩
  have he : T (x - ∑ i ∈ s, x i • Pi.single i 1) = 0 := by
    apply hs
    intro i hi
    simp [Finset.sum_apply,Pi.single_apply,hi]
  rw [map_sub,sub_eq_zero,map_sum] at he
  rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,b.constr_basis,smul_eq_mul,smul_eq_mul,mul_comm]

variable {E H : Type*}
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [ContinuousSMul ℂ E]
    [LocallyConvexSpace ℝ E] [CompleteSpace E] [FirstCountableTopology E]
    [AddCommGroup H] [Module ℂ H]
    (π : E →ₗ[ℂ] H) (hπ : Surjective π) (e : H ≃ₗ[ℂ] Module.Dual ℂ Z)
    (he : ∀ z, Continuous fun x ↦ e (π x) z)

def coordinates (b : Module.Basis I ℂ Z) : E →L[ℂ] (I → ℂ) where
  toLinearMap := ((b.constr ℂ (M' := ℂ)).symm.toLinearMap.comp e.toLinearMap).comp π
  cont := continuous_pi fun i ↦ he (b i)

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [CompleteSpace E] [FirstCountableTopology E] in
include hπ in
theorem coordinates_surjective (b : Module.Basis I ℂ Z) :
    Surjective (coordinates π e he b) :=
  (b.constr ℂ (M' := ℂ)).symm.surjective.comp (e.surjective.comp hπ)

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [CompleteSpace E] in
include hπ he in
theorem basis_countable (b : Module.Basis I ℂ Z) : Countable I :=
  countable_coordinates _ (coordinates_surjective π hπ e he b)

include hπ he in
theorem represents (T : H →ₗ[ℂ] ℂ) (h : Continuous (fun x ↦ T (π x))) :
    ∃ z : Z, ∀ x, T x = e x z := by
  let b := Module.Free.chooseBasis ℂ Z
  let := basis_countable π hπ e he b
  let f := coordinates π e he b
  have hf : Surjective f := coordinates_surjective π hπ e he b
  have ho : IsOpenMap f := FrechetOpen.isOpenMap_frechet (f.restrictScalars ℝ) hf
  let S := T.comp (e.symm.toLinearMap.comp (b.constr ℂ (M' := ℂ)).toLinearMap)
  have hS : Continuous S := by
    apply (ho.isQuotientMap f.continuous hf).continuous_iff.mpr
    refine h.congr fun x ↦ ?_
    change T (π x) = T (e.symm (b.constr ℂ ((b.constr ℂ).symm (e (π x)))))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
  obtain ⟨z,hz⟩ := product_eval b S hS
  refine ⟨z,fun x ↦ ?_⟩
  have k := hz ((b.constr ℂ).symm (e x))
  change T (e.symm (b.constr ℂ ((b.constr ℂ).symm (e x)))) = _ at k
  rwa [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply] at k

end ANNS.FullTestDuality
