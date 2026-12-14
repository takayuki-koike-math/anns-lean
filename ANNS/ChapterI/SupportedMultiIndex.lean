module

public import ANNS.ChapterI.MultiIndexSeminorms
public import ANNS.ChapterI.SmoothSupported

/-! # Exact canonical multiindex seminorms for fixed support, ANNS I.6.44 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology TopologicalSpace NNReal
open scoped ContDiff Distributions

namespace ANNS.SmoothSupported
open ANNS.SmoothPartials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
variable (b : Module.Basis (Fin n) ℝ E) (K : Compacts E)

/-- The actual coordinate partial derivatives restricted to the compact support. -/
def multiIndexJet (m : ℕ) : Space K →ₗ[ℂ] C(K, MultiIndex n m → ℂ) where
  toFun f := ⟨fun x α ↦ ANNS.SmoothFunctions.coefficients b m
      (ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m f x) (canonicalDirections α),
    continuous_pi (fun α ↦ (continuous_apply (canonicalDirections α)).comp
      ((ANNS.SmoothFunctions.coefficientsCLM b m).continuous.comp
        ((ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m f).continuous.comp continuous_subtypeVal)))⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro x
    funext α
    simp only [map_add, add_apply, Pi.add_apply, ContinuousMap.add_apply]
    rfl
  map_smul' c f := by
    apply ContinuousMap.ext
    intro x
    funext α
    simp only [map_smul, smul_apply, Pi.smul_apply, ContinuousMap.smul_apply]
    rfl

theorem multiIndexJet_apply (m : ℕ) (f : Space K) (x : K) (α : MultiIndex n m) :
    multiIndexJet b K m f x α = coordinatePartial b α f x := by
  change (ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m f x)
    (b ∘ canonicalDirections α) = _
  rw [ContDiffMapSupportedIn.structureMapCLM_top_apply]
  exact (partial_eq_iteratedFDeriv b isOpen_univ f.contDiff.contDiffOn α (mem_univ x)).symm

def multiIndexSeminorm (m : ℕ) : Seminorm ℂ (Space K) :=
  (normSeminorm ℂ C(K, MultiIndex n m → ℂ)).comp (multiIndexJet b K m)

theorem multiIndexSeminorm_le (m : ℕ) (f : Space K) :
    multiIndexSeminorm b K m f ≤ ‖ANNS.SmoothFunctions.coefficientsCLM b m‖ *
      ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K m f := by
  change ‖multiIndexJet b K m f‖ ≤ ‖ANNS.SmoothFunctions.coefficientsCLM b m‖ *
    ‖ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m f‖
  apply (ContinuousMap.norm_le _ (show 0 ≤
    ‖ANNS.SmoothFunctions.coefficientsCLM b m‖ *
      ‖ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m f‖ by positivity)).mpr
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro α
  exact (norm_le_pi_norm (ANNS.SmoothFunctions.coefficients b m
    (ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m f x)) (canonicalDirections α)).trans
      (((ANNS.SmoothFunctions.coefficientsCLM b m).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left
          ((ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m f).norm_coe_le_norm x) (norm_nonneg _)))

/-- The global operator norm is controlled by canonical partials on K; outside K every jet vanishes. -/
theorem seminorm_le_multiIndexSeminorm (m : ℕ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : Space K,
      ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K m f ≤ C * multiIndexSeminorm b K m f := by
  obtain ⟨C, hC, hb⟩ := ANNS.SmoothFunctions.norm_le_coefficients b m
  refine ⟨C, hC, fun f ↦ ?_⟩
  change ‖ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m f‖ ≤ C * ‖multiIndexJet b K m f‖
  apply (BoundedContinuousFunction.norm_le (mul_nonneg C.coe_nonneg (norm_nonneg _))).mpr
  intro x
  rw [ContDiffMapSupportedIn.structureMapCLM_top_apply]
  by_cases hx : x ∈ K
  · apply (hb _).trans
    apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro v
    have heq : ANNS.SmoothFunctions.coefficients b m (iteratedFDeriv ℝ m f x) v =
        multiIndexJet b K m f ⟨x, hx⟩ (wordIndex v) := by
      rw [multiIndexJet_apply]
      exact iteratedFDeriv_eq_partial b isOpen_univ f.contDiff.contDiffOn v (mem_univ x)
    rw [heq]
    exact (norm_le_pi_norm (multiIndexJet b K m f ⟨x, hx⟩) (wordIndex v)).trans
      ((multiIndexJet b K m f).norm_coe_le_norm ⟨x, hx⟩)
  · have hz : iteratedFDeriv ℝ m f x = 0 := by
      apply notMem_support.mp
      exact fun h ↦ hx (f.tsupport_subset (support_iteratedFDeriv_subset m h))
    rw [hz, norm_zero]
    positivity

theorem withMultiIndexSeminorms : WithSeminorms (multiIndexSeminorm b K) := by
  classical
  apply (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K).congr
  · intro m
    refine ⟨{m}, ‖ANNS.SmoothFunctions.coefficientsCLM b m‖₊, ?_⟩
    intro f
    simp only [Finset.sup_singleton, smul_apply, NNReal.smul_def]
    exact multiIndexSeminorm_le b K m f
  · intro m
    obtain ⟨C, _, h⟩ := seminorm_le_multiIndexSeminorm b K m
    refine ⟨{m}, C, ?_⟩
    intro f
    simp only [Finset.sup_singleton, smul_apply, NNReal.smul_def]
    exact h f

/-- ANNS rho_{K,j}, taking the maximum over all canonical multiindices of degree at most j. -/
def annsSeminorm (j : ℕ) : Seminorm ℂ (Space K) :=
  (Finset.range (j + 1)).sup (multiIndexSeminorm b K)

theorem withANNSseminorms : WithSeminorms (annsSeminorm b K) := by
  classical
  apply (withMultiIndexSeminorms b K).congr
  · intro j
    exact ⟨Finset.range (j + 1), 1, by simp only [one_smul]; exact le_rfl⟩
  · intro j
    refine ⟨{j}, 1, ?_⟩
    simp only [Finset.sup_singleton, one_smul]
    exact Finset.le_sup (f := multiIndexSeminorm b K) (Finset.mem_range.mpr (Nat.lt_succ_self j))

end ANNS.SmoothSupported
