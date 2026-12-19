module

public import ANNS.ChapterIII.AreaSummability
public import ANNS.ChapterIII.SheetFiberSum

/-! # ANNS III.2.99. Area formula with multiplicity for a C¹ map between equal dimensional real spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Slicing

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Classical ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {s : Set E} {F : E → E} {v : E → ℂ}


/-- The multiplicity sum is absolutely summable almost everywhere, integrable,
and integrates to the indicated value. -/
def SumIntegral {X Y : Type} [MeasurableSpace Y] (μ : Measure Y) (G : Y → X → ℂ) (c : ℂ) : Prop :=
  ∃ g : Y → ℂ, Integrable g μ ∧ (∀ᵐ y ∂μ,HasSum (G y) (g y)) ∧ (∫ y, g y ∂μ) = c

theorem ignored (μ : Measure E) [μ.IsAddHaarMeasure]
    (hf : ∀ z ∈ s,ContDiffAt ℝ 1 F z) {t : Set E} (ht : ∀ z ∈ s,z ∉ t → (fderiv ℝ F z).det = 0) :
    ∀ᵐ y ∂μ,∀ z ∈ s,F z = y → z ∈ t := by
  refine ae_iff.mpr (measure_mono_null (t := F '' (s \ t)) ?_ ?_)
  · intro y hy
    by_contra hn
    exact hy fun z hz he ↦ Classical.byContradiction fun h ↦ hn ⟨z,⟨hz,h⟩,he⟩
  exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (fun x hx ↦ ((hf x hx.1).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    fun z hz ↦ ht z hz.1 hz.2

theorem area (hs : IsOpen s) (hf : ∀ z ∈ s,ContDiffAt ℝ 1 F z)
    (hv : IntegrableOn (weighted F v) s μ) :
    SumIntegral μ (fiber s F v) (∫ x in s, weighted F v x ∂μ) := by
  obtain ⟨U,hu,hd,he⟩ := sheets hs hf
  have sub : (⋃ i,U i) ⊆ s := iUnion_subset (fun i ↦ (hu i).2.1)
  have h (i : ℕ) := integral_sheet (hu i).1
    (fun x hx ↦ (hf x ((hu i).2.1 hx)).differentiableAt one_ne_zero)
    (hu i).2.2 (hv.mono_set (hu i).2.1)
  let G (i : ℕ) := sheet F v (U i)
  have hi (i) : Integrable (G i) μ := (h i).1
  have hn : Summable fun i ↦ ∫ y, ‖G i y‖ ∂μ := by
    simp_rw [G,fun i ↦ (h i).2.2]
    exact (hasSum_integral_iUnion (fun i ↦ (hu i).1) hd ((hv.mono_set sub).norm)).summable
  obtain ⟨hg,ha⟩ := summability hi hn
  refine ⟨_,hg,?_,?_⟩
  · filter_upwards [ha,ignored μ hf he] with y ht hy
    exact sheet_fiber (fun i ↦ (hu i).2.1) (fun i ↦ (hu i).2.2) hd hy ht
  rw [← integral_tsum_of_summable_integral_norm hi hn]
  simp_rw [G,fun i ↦ (h i).2.1]
  rw [(hasSum_integral_iUnion (fun i ↦ (hu i).1) hd (hv.mono_set sub)).tsum_eq]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs.measurableSet sub
  intro z hz
  simp [weighted,he z hz.1 hz.2]

end ANNS.ChapterIII.Slicing
