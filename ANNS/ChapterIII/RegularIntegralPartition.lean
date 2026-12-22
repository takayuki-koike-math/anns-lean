module

public import ANNS.ChapterIII.RegularIntegralTheorem

/-! # ANNS III.2.96. Countable splitting of an integrable weighted density. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

open Function Set Filter MeasureTheory OrientedAtlasIntegral
variable {X E ι κ : Type} [MeasurableSpace E] {μ : Measure E}

theorem sum_integrals [Countable ι] {F : E → ℂ} {V : ι → E → ℝ}
    (hf : Integrable F μ) (hv : ∀ i, AEStronglyMeasurable (V i) μ)
    (hn : ∀ i x, 0 ≤ V i x) (hs : ∀ x, HasSum (fun i => V i x) 1) :
    HasSum (fun i => ∫ z, V i z • F z ∂μ) (∫ z, F z ∂μ) := by
  refine hasSum_integral_of_dominated_convergence (fun i z => V i z * ‖F z‖)
    (fun i => (hv i).smul hf.aestronglyMeasurable) ?_ ?_ ?_ ?_
  · exact fun i => ae_of_all _ fun z => le_of_eq (by rw [norm_smul,Real.norm_of_nonneg (hn i z)])
  · exact ae_of_all _ fun z => ((hs z).mul_right _).summable
  · apply hf.norm.congr
    exact ae_of_all _ fun z => (((hs z).mul_right ‖F z‖).tsum_eq.trans (one_mul _)).symm
  · exact ae_of_all _ fun z => by simpa only [one_smul] using (hs z).smul_const (F z)

variable [TopologicalSpace X] [NormedAddCommGroup E] [BorelSpace E]
    {c : OpenPartialHomeomorph X E} {w : X → ℝ} {f : E → ℂ}

theorem chart_integral_partition [Countable ι]
    (hf : IntegrableOn (fun z => w (c.symm z) • f z) c.target μ)
    (v : ι → X → ℝ) (hv : ∀ i, Continuous (v i))
    (hn : ∀ i x, 0 ≤ v i x) (hs : ∀ x, HasSum (fun i => v i x) 1) :
    HasSum (fun i => chartIntegral c μ f (fun x => w x * v i x)) (chartIntegral c μ f w) := by
  have ht := sum_integrals (V := fun i z => v i (c.symm z)) hf
    (fun i => ((hv i).comp_continuousOn c.continuousOn_symm).aestronglyMeasurable
      c.open_target.measurableSet) (fun i _ => hn i _) (fun _ => hs _)
  apply ht.congr_fun
  intro i
  unfold chartIntegral
  apply setIntegral_congr_fun c.open_target.measurableSet
  intro z _
  exact (congrArg (· • f z) (mul_comm _ _)).trans (mul_smul _ _ _)

theorem chart_bounded_factor
    (hf : IntegrableOn (fun z => w (c.symm z) • f z) c.target μ)
    {v : X → ℝ} (hv : Continuous v) {M : ℝ} (hm : ∀ x, ‖v x‖ ≤ M) :
    IntegrableOn (fun z => (w (c.symm z) * v (c.symm z)) • f z) c.target μ := by
  have ht := hf.bdd_smul M
    ((hv.comp_continuousOn c.continuousOn_symm).aestronglyMeasurable c.open_target.measurableSet)
    (ae_of_all _ fun _ => hm _)
  exact ht.congr (ae_of_all _ fun z =>
    ((congrArg (· • f z) (mul_comm _ _)).trans (mul_smul _ _ _)).symm)

end ANNS.ChapterIII.RegularIntegration

