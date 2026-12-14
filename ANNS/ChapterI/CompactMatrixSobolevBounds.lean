module

public import ANNS.ChapterI.CompactPullbackLpBounds
public import ANNS.ChapterI.PartialJetBounds
public import ANNS.ChapterI.CompactSmoothL2Jets

/-! # L² bounds for every derivative of a compact matrix pullback

The chain and product rules give a pointwise bound by a finite sum of source
jets. Integrating that bound uses the proved inverse-Jacobian estimate. The
constant is uniform in the functions and is constructed, not a hypothesis.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal Classical

namespace ANNS.CompactJets
open SmoothFields SmoothPartials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E)
    {ι : Type*} [Fintype ι]

abbrev Index (ι : Type*) (d k : ℕ) := ι × (Σ m : Fin (k+1),MultiIndex d m.val)

def pointSum (k : ℕ) (f : ι → compactSubmodule E) : E → ℝ :=
  ∑ z : Index ι d k,fun x ↦ ‖partialLM b z.2.2 (f z.1) x‖

theorem pointSum_nonneg (k : ℕ) (f : ι → compactSubmodule E) (x : E) :
    0 ≤ pointSum b k f x := by
  rw [pointSum,Finset.sum_apply]
  exact Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)

theorem partial_le_pointSum (k : ℕ) (f : ι → compactSubmodule E) (i : ι)
    {m : ℕ} (hm : m ≤ k) (α : MultiIndex d m) (x : E) :
    ‖partialLM b α (f i) x‖ ≤ pointSum b k f x := by
  let z : Index ι d k := (i,⟨⟨m,Nat.lt_succ_of_le hm⟩,α⟩)
  rw [pointSum,Finset.sum_apply]
  have H : ‖partialLM b z.2.2 (f z.1) x‖ ≤
      ∑ w : Index ι d k,‖partialLM b w.2.2 (f w.1) x‖ :=
    Finset.single_le_sum (s := (Finset.univ : Finset (Index ι d k)))
      (f := fun w : Index ι d k ↦ ‖partialLM b w.2.2 (f w.1) x‖)
      (fun w _ ↦ norm_nonneg _) (Finset.mem_univ z)
  exact H

variable [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem pointSum_memLp (k : ℕ) (f : ι → compactSubmodule E) :
    MemLp (pointSum b k f) 2 μ := by
  unfold pointSum
  exact memLp_finsetSum' Finset.univ
    (fun (z : Index ι d k) _ ↦ (partial_memLp b μ z.2.2 (f z.1)).norm)

omit [FiniteDimensional ℝ E] in
theorem pointSum_eLpNorm_le (k : ℕ) (f : ι → compactSubmodule E) :
    eLpNorm (pointSum b k f) 2 μ ≤
      ∑ z : Index ι d k,eLpNorm (partialLM b z.2.2 (f z.1)) 2 μ := by
  have h := eLpNorm_sum_le (μ := μ) (p := 2)
    (f := fun z : Index ι d k ↦ fun x ↦ ‖partialLM b z.2.2 (f z.1) x‖)
    (s := Finset.univ) (by norm_num)
  simpa only [pointSum,eLpNorm_norm _ (partial_memLp b μ _ _).aestronglyMeasurable]
    using h

omit [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] in
theorem partial_eLpNorm_restrict {K : Set E} (hK : MeasurableSet K)
    {k : ℕ} (α : MultiIndex d k) (g : compactSubmodule E)
    (hg : tsupport g.val.val ⊆ K) :
    eLpNorm (partialLM b α g) 2 μ=eLpNorm (partialLM b α g) 2 (μ.restrict K) := by
  have he : K.indicator (partialLM b α g)=partialLM b α g := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      exact (image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hg (partial_tsupport_subset b α g h)))).symm
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet,he]

theorem matrix_partial_eLpNorm_bound (e : OpenPartialHomeomorph E E)
    (hφ : ContDiffOn ℝ (∞ : ℕ∞ω) e e.source) (hψ : ContDiffOn ℝ 1 e.symm e.target)
    {K : Set E} (hK : IsCompact K) (hKS : K ⊆ e.source)
    (A : ι → E → ℂ) (hA : ∀ i,ContDiffOn ℝ (∞ : ℕ∞ω) (A i) e.source) (k : ℕ) :
    ∃ c : ℝ≥0∞,c ≠ ⊤ ∧ ∀ (f : ι → compactSubmodule E) (g : compactSubmodule E),
      tsupport g.val.val ⊆ K →
      EqOn g.val.val (fun x ↦ ∑ i,A i x * (f i).val.val (e x)) e.source →
      ∀ α : MultiIndex d k,eLpNorm (partialLM b α g) 2 μ ≤
        c * ∑ z : Index ι d k,eLpNorm (partialLM b z.2.2 (f z.1)) 2 μ := by
  obtain ⟨c,hc,hpoint⟩ := PartialJetBounds.matrix_partial_bound b isOpen_univ e.open_source hK hKS
    e hφ (fun _ _ ↦ mem_univ _) A hA k
  obtain ⟨J,hJ,hcomp⟩ := CoordinateMeasureChange.compact_comp_eLpNorm_bound (F := ℝ) μ e hψ hK hKS
  refine ⟨ENNReal.ofReal c * J,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ,?_⟩
  intro f g hg heq α
  have hsmooth : ContDiffOn ℝ (∞ : ℕ∞ω) (fun x ↦ ∑ i,A i x * (f i).val.val (e x)) e.source :=
    ContDiffOn.sum (fun i _ ↦ (hA i).mul ((smooth E ℂ (f i).val).contDiffOn.comp hφ
      (fun _ _ ↦ mem_univ _)))
  have hpoint' : ∀ x ∈ K,‖partialLM b α g x‖ ≤ c * pointSum b k f (e x) := by
    intro x hx
    have he : g.val.val =ᶠ[𝓝 x] (fun y ↦ ∑ i,A i y * (f i).val.val (e y)) :=
      Filter.eventually_of_mem (e.open_source.mem_nhds (hKS hx)) (fun y hy ↦ heq hy)
    have hd := congrArg (fun L : E [×k]→L[ℝ] ℂ ↦ L (b ∘ canonicalDirections α))
      ((he.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds)
    rw [← partial_eq_iteratedFDeriv b isOpen_univ (smooth E ℂ g.val).contDiffOn α (mem_univ x),
      ← partial_eq_iteratedFDeriv b e.open_source hsmooth α (hKS hx)] at hd
    change ‖coordinatePartial b α g.val.val x‖ ≤ _
    rw [hd]
    exact hpoint (fun i ↦ (f i).val.val) (fun i ↦ (smooth E ℂ (f i).val).contDiffOn)
      x hx (pointSum b k f (e x)) (pointSum_nonneg b k f (e x))
      (fun i m hm β ↦ partial_le_pointSum b k f i hm β (e x)) α
  rw [partial_eLpNorm_restrict b μ hK.measurableSet α g hg]
  have hm := (partial_memLp b μ α g).restrict K
  have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (g := pointSum b k f ∘ e) (c := c) hm.aestronglyMeasurable
    ((ae_restrict_mem hK.measurableSet).mono (fun x hx ↦ by
      simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (pointSum_nonneg b k f (e x))]
        using hpoint' x hx)) (2 : ℝ≥0∞)
  calc
    _ ≤ ENNReal.ofReal c * eLpNorm (pointSum b k f ∘ e) 2 (μ.restrict K) := hle
    _ ≤ ENNReal.ofReal c * (J * eLpNorm (pointSum b k f) 2 μ) :=
      mul_le_mul_of_nonneg_left (hcomp _ (pointSum_memLp b μ k f)) (by positivity)
    _ ≤ ENNReal.ofReal c * (J * ∑ z : Index ι d k,eLpNorm (partialLM b z.2.2 (f z.1)) 2 μ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pointSum_eLpNorm_le b μ k f) (by positivity)) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

omit [FiniteDimensional ℝ E] in
theorem partialL2_norm_eq_eLpNorm {k : ℕ} (α : MultiIndex d k) (f : compactSubmodule E) :
    ‖partialL2 b μ α f‖=(eLpNorm (partialLM b α f) 2 μ).toReal :=
  Lp.norm_toLp _ (partial_memLp b μ α f)

theorem matrix_partialL2_bound (e : OpenPartialHomeomorph E E)
    (hφ : ContDiffOn ℝ (∞ : ℕ∞ω) e e.source) (hψ : ContDiffOn ℝ 1 e.symm e.target)
    {K : Set E} (hK : IsCompact K) (hKS : K ⊆ e.source)
    (A : ι → E → ℂ) (hA : ∀ i,ContDiffOn ℝ (∞ : ℕ∞ω) (A i) e.source) (k : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ (f : ι → compactSubmodule E) (g : compactSubmodule E),
      tsupport g.val.val ⊆ K →
      EqOn g.val.val (fun x ↦ ∑ i,A i x * (f i).val.val (e x)) e.source →
      ∀ α : MultiIndex d k,‖partialL2 b μ α g‖ ≤
        c * ∑ z : Index ι d k,‖partialL2 b μ z.2.2 (f z.1)‖ := by
  obtain ⟨c,hc,hbound⟩ := matrix_partial_eLpNorm_bound b μ e hφ hψ hK hKS A hA k
  refine ⟨c.toReal,ENNReal.toReal_nonneg,?_⟩
  intro f g hg heq α
  have hf : ∀ z : Index ι d k,eLpNorm (partialLM b z.2.2 (f z.1)) 2 μ ≠ ⊤ :=
    fun z ↦ (partial_memLp b μ z.2.2 (f z.1)).eLpNorm_ne_top
  have H := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hc (ENNReal.sum_ne_top.mpr (fun z _ ↦ hf z))) (hbound f g hg heq α)
  rw [ENNReal.toReal_mul,ENNReal.toReal_sum (fun z _ ↦ hf z)] at H
  simpa only [← partialL2_norm_eq_eLpNorm] using H

end ANNS.CompactJets
