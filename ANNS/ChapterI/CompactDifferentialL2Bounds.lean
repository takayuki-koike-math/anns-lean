module

public import ANNS.ChapterI.CompactDifferentialBounds
public import ANNS.ChapterI.CompactMatrixSobolevBounds
public import ANNS.ChapterI.SmoothPartialLocality

/-! # Integrated local estimates for actual differential pullbacks

The inverse Jacobian controls the measure change. The resulting L2 bound
uses only the actual source partial derivatives through order k+m.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal Classical

namespace ANNS.CompactDifferentialBounds
open SmoothFields SmoothPartials CompactJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E)
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem expression_eLpNorm_bound (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ ∞ e e.source) (he' : ContDiffOn ℝ 1 e.symm e.target)
    {K : Set E} (hK : IsCompact K) (hKS : K ⊆ e.source)
    (order : κ → ℕ) (β : ∀ j,MultiIndex d (order j))
    (a : κ → E → ℂ) (ha : ∀ j,ContDiffOn ℝ ∞ (a j) e.source)
    (A : κ → ι → E → ℂ) (hA : ∀ j i,ContDiffOn ℝ ∞ (A j i) e.source)
    (k m : ℕ) (hm : ∀ j,order j ≤ m) :
    ∃ c : ℝ≥0∞,c ≠ ⊤ ∧ ∀ (f : ι → compactSubmodule E) (g : compactSubmodule E),
      tsupport g.val.val ⊆ K →
      EqOn g.val.val (expression b e order β a A (fun i ↦ (f i).val.val)) e.source →
      ∀ α : MultiIndex d k,eLpNorm (partialLM b α g) 2 μ ≤
        c * ∑ z : CompactJets.Index ι d (k+m),eLpNorm (partialLM b z.2.2 (f z.1)) 2 μ := by
  obtain ⟨c,_,hpoint⟩ := expression_partial_bound b isOpen_univ e.open_source hK hKS
    e he (fun _ _ ↦ mem_univ _) order β a ha A hA k m hm
  obtain ⟨J,hJ,hcomp⟩ := CoordinateMeasureChange.compact_comp_eLpNorm_bound (F := ℝ) μ e he' hK hKS
  refine ⟨ENNReal.ofReal c*J,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ,?_⟩
  intro f g hg heq α
  have hpoint' : ∀ x ∈ K,‖partialLM b α g x‖ ≤ c*pointSum b (k+m) f (e x) := by
    intro x hx
    change ‖coordinatePartial b α g.val.val x‖ ≤ _
    rw [partial_congr_on b α e.open_source heq (hKS hx)]
    exact hpoint (fun i ↦ (f i).val.val) (fun i ↦ (smooth E ℂ (f i).val).contDiffOn)
      x hx (pointSum b (k+m) f (e x)) (pointSum_nonneg b (k+m) f (e x))
      (fun i q hq γ ↦ partial_le_pointSum b (k+m) f i hq γ (e x)) α
  rw [partial_eLpNorm_restrict b μ hK.measurableSet α g hg]
  have hgLp := (partial_memLp b μ α g).restrict K
  have H := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (g := pointSum b (k+m) f ∘ e) (c := c) hgLp.aestronglyMeasurable
    ((ae_restrict_mem hK.measurableSet).mono (fun x hx ↦ by
      simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (pointSum_nonneg b (k+m) f (e x))]
        using hpoint' x hx)) (2 : ℝ≥0∞)
  calc
    _ ≤ ENNReal.ofReal c*eLpNorm (pointSum b (k+m) f ∘ e) 2 (μ.restrict K) := H
    _ ≤ ENNReal.ofReal c*(J*eLpNorm (pointSum b (k+m) f) 2 μ) :=
      mul_le_mul_of_nonneg_left (hcomp _ (pointSum_memLp b μ (k+m) f)) (by positivity)
    _ ≤ ENNReal.ofReal c*(J*∑ z : CompactJets.Index ι d (k+m),eLpNorm (partialLM b z.2.2 (f z.1)) 2 μ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pointSum_eLpNorm_le b μ (k+m) f) (by positivity)) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

theorem expression_partialL2_bound (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ ∞ e e.source) (he' : ContDiffOn ℝ 1 e.symm e.target)
    {K : Set E} (hK : IsCompact K) (hKS : K ⊆ e.source)
    (order : κ → ℕ) (β : ∀ j,MultiIndex d (order j))
    (a : κ → E → ℂ) (ha : ∀ j,ContDiffOn ℝ ∞ (a j) e.source)
    (A : κ → ι → E → ℂ) (hA : ∀ j i,ContDiffOn ℝ ∞ (A j i) e.source)
    (k m : ℕ) (hm : ∀ j,order j ≤ m) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ (f : ι → compactSubmodule E) (g : compactSubmodule E),
      tsupport g.val.val ⊆ K →
      EqOn g.val.val (expression b e order β a A (fun i ↦ (f i).val.val)) e.source →
      ∀ α : MultiIndex d k,‖partialL2 b μ α g‖ ≤
        c * ∑ z : CompactJets.Index ι d (k+m),‖partialL2 b μ z.2.2 (f z.1)‖ := by
  obtain ⟨c,hc,hb⟩ := expression_eLpNorm_bound b μ e he he' hK hKS order β a ha A hA k m hm
  refine ⟨c.toReal,ENNReal.toReal_nonneg,?_⟩
  intro f g hg heq α
  have hf : ∀ z : CompactJets.Index ι d (k+m),eLpNorm (partialLM b z.2.2 (f z.1)) 2 μ ≠ ⊤ :=
    fun z ↦ (partial_memLp b μ z.2.2 (f z.1)).eLpNorm_ne_top
  have H := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hc (ENNReal.sum_ne_top.mpr (fun z _ ↦ hf z))) (hb f g hg heq α)
  rw [ENNReal.toReal_mul,ENNReal.toReal_sum (fun z _ ↦ hf z)] at H
  simpa only [← partialL2_norm_eq_eLpNorm] using H

end ANNS.CompactDifferentialBounds
