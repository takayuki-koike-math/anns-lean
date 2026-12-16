module

public import ANNS.ChapterIII.HardyParameter

/-! # ANNS III.1, formula (117) with the supremum over all parameters -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : Set E} {U : Set E} {r ρ : ℝ} {f g : E × W ι → ℂ}

open UniformSpace
variable [Nonempty ι] [CompactSpace ↥K] {hr : 0 < r}

omit [Nonempty ι] in
theorem norm_le_of_energy (hf : RegularOn K r f) (hg : RegularOn K r g)
    (h : ∀ z ∈ K, energy r (fun w ↦ f (z,w)) ≤ energy r (fun w ↦ g (z,w))) :
    ‖ofAnalytic hr hf‖ ≤ ‖ofAnalytic hr hg‖ := by
  refine ((slices hr hf).norm_le (norm_nonneg _)).mpr fun z ↦ ?_
  refine le_trans ?_ ((slices hr hg).norm_coe_le_norm z)
  rw [slices_apply,slices_apply,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),trace_sq,trace_sq]
  exact h _ z.property

/-- Arbitrary finite collections of homogeneous degrees, including the empty set.
Take T = Finset.range N for the two inequalities in formula (117). -/
theorem formula_117_sup [FiniteDimensional ℂ E] (hr : 0 < r)
    (hf : RegularOn K r f) (T : Finset ℕ) :
    ∃ (c : E → (ι → ℕ) → ℂ) (hc : ∀ a, AnalyticOnNhd ℂ (fun z ↦ c z a) K),
      (∀ z ∈ K, ∀ P, HasFPowerSeriesAt (fun w ↦ f (z,w)) P 0 → c z = coefficients P) ∧
      ‖ofAnalytic hr (analytic_truncation hc T)‖ ≤ ‖ofAnalytic hr hf‖ ∧
      ‖ofAnalytic hr (hf.sub (analytic_truncation hc T))‖ ≤ ‖ofAnalytic hr hf‖ := by
  obtain ⟨c,hc,he⟩ := analytic_coefficients hr hf
  refine ⟨c,hc,he,norm_le_of_energy _ _ ?_,norm_le_of_energy _ _ ?_⟩
  · intro z hz
    have hs := slice_regular hf hz
    obtain ⟨P,hP⟩ := hs _ (mem_closedBall_self hr.le)
    have hi := formula_117 hr.le hs hP T
    rw [← he z hz P hP] at hi
    exact hi.1
  · intro z hz
    have hs := slice_regular hf hz
    obtain ⟨P,hP⟩ := hs _ (mem_closedBall_self hr.le)
    have hi := formula_117 hr.le hs hP T
    rw [← he z hz P hP] at hi
    exact hi.2

end ANNS.ChapterIII.Hardy
