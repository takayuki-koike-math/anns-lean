module

public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic

/-! # Compact diagonal operators on ℓ²

Uniform decay outside finite sets gives finite-rank approximations in
operator norm. This is the analytic compactness argument used for the
Fourier model in ANNS I.8.25; no compactness premise is accepted.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped ComplexConjugate lp Classical

namespace ANNS.CompactDiagonal

variable {ι : Type*}

abbrev L2 (ι : Type*) := lp (fun _ : ι ↦ ℂ) 2

def diagonal (a : ι → ℂ) {K : ℝ} (hK : 0 ≤ K) (ha : ∀ i,‖a i‖ ≤ K) :
    L2 ι →L[ℂ] L2 ι :=
  lp.mapCLM 2 (fun i ↦ a i • ContinuousLinearMap.id ℂ ℂ) hK
    (fun i ↦ by simpa only [norm_smul,ContinuousLinearMap.norm_id,mul_one] using ha i)

theorem diagonal_apply (a : ι → ℂ) {K : ℝ} (hK : 0 ≤ K) (ha : ∀ i,‖a i‖ ≤ K)
    (u : L2 ι) (i : ι) : diagonal a hK ha u i=a i*u i := rfl

theorem diagonal_norm_le (a : ι → ℂ) {K : ℝ} (hK : 0 ≤ K) (ha : ∀ i,‖a i‖ ≤ K) :
    ‖diagonal a hK ha‖ ≤ K := lp.norm_mapCLM_le _ _ _ _

theorem diagonal_injective (a : ι → ℂ) {K : ℝ} (hK : 0 ≤ K) (ha : ∀ i,‖a i‖ ≤ K)
    (hne : ∀ i,a i ≠ 0) : Injective (diagonal a hK ha) := by
  intro u v huv
  apply lp.ext
  funext i
  have h := congrArg (fun w : L2 ι ↦ w i) huv
  exact mul_left_cancel₀ (hne i) h

theorem diagonal_dense (a : ι → ℂ) {K : ℝ} (hK : 0 ≤ K) (ha : ∀ i,‖a i‖ ≤ K)
    (hne : ∀ i,a i ≠ 0) : DenseRange (diagonal a hK ha) := by
  have hs (i : ι) (c : ℂ) : lp.single 2 i c ∈ LinearMap.range (diagonal a hK ha).toLinearMap := by
    refine ⟨lp.single 2 i ((a i)⁻¹*c),?_⟩
    apply lp.ext
    funext j
    change a j*(lp.single 2 i ((a i)⁻¹*c) : L2 ι) j=(lp.single 2 i c : L2 ι) j
    by_cases hj : j=i
    · subst j
      simp [hne i]
    · simp only [lp.coeFn_single,Pi.single_eq_of_ne hj,mul_zero]
  intro u
  apply isClosed_closure.mem_of_tendsto (lp.hasSum_single (by norm_num) u)
  exact Filter.Eventually.of_forall fun s ↦ subset_closure
    (Submodule.sum_mem _ (fun i _ ↦ hs i (u i)))

def truncation (a : ι → ℂ) (s : Finset ι) : L2 ι →L[ℂ] L2 ι :=
  ∑ i ∈ s,a i • ((lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ ℂ) 2 i).comp
    (lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 i))

theorem truncation_apply (a : ι → ℂ) (s : Finset ι) (u : L2 ι) (i : ι) :
    truncation a s u i=if i ∈ s then a i*u i else 0 := by
  simp only [truncation,sum_apply,smul_apply,
    ContinuousLinearMap.comp_apply,lp.singleContinuousLinearMap_apply,lp.coeFn_sum,
    Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_single,smul_eq_mul]
  simp [Pi.single_apply,mul_ite,lp.evalCLM,lp.evalₗ]

theorem truncation_compact (a : ι → ℂ) (s : Finset ι) : IsCompactOperator (truncation a s) := by
  have hi : IsCompactOperator (id : ℂ → ℂ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
  have ht (i : ι) : IsCompactOperator
      (a i • ((lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ ℂ) 2 i).comp
        (lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 i))) :=
    ((hi.clm_comp (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ ℂ) 2 i)).comp_clm
      (lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 i)).smul (a i)
  induction s using Finset.induction_on with
  | empty =>
      change (0 : L2 ι →L[ℂ] L2 ι) ∈ compactOperator (RingHom.id ℂ) (L2 ι) (L2 ι)
      exact Submodule.zero_mem _
  | @insert i s his ih =>
      have he : truncation a (insert i s)=
          a i • ((lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ ℂ) 2 i).comp
            (lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 i))+truncation a s := by
        simp only [truncation,Finset.sum_insert his]
      rw [he]
      exact (ht i).add ih

theorem diagonal_sub_truncation_norm_le (a : ι → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (ha : ∀ i,‖a i‖ ≤ K) (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε)
    (ht : ∀ i ∉ s,‖a i‖ ≤ ε) : ‖diagonal a hK ha-truncation a s‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro u
  have h := lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    (x := (diagonal a hK ha-truncation a s) u) (y := (ε : ℂ) • u) (fun i ↦ by
      change ‖diagonal a hK ha u i-truncation a s u i‖ ≤ ‖(ε : ℂ)*u i‖
      rw [diagonal_apply,truncation_apply]
      by_cases hi : i ∈ s
      · simp only [ite_eq_left hi,sub_self,norm_zero]
        positivity
      · simp only [ite_eq_right hi,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hε]
        exact mul_le_mul_of_nonneg_right (ht i hi) (norm_nonneg _))
  simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hε] using h

theorem diagonal_compact (a : ι → ℂ) {K : ℝ} (hK : 0 ≤ K) (ha : ∀ i,‖a i‖ ≤ K)
    (ht : ∀ ε : ℝ,0 < ε → ∃ s : Finset ι,∀ i ∉ s,‖a i‖ ≤ ε) :
    IsCompactOperator (diagonal a hK ha) := by
  apply isClosed_setOfPred_isCompactOperator.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s,hs⟩ := ht (ε/2) (half_pos hε)
  refine ⟨truncation a s,truncation_compact a s,?_⟩
  rw [dist_eq_norm]
  exact (diagonal_sub_truncation_norm_le a hK ha s (half_pos hε).le hs).trans_lt (half_lt_self hε)

end ANNS.CompactDiagonal
