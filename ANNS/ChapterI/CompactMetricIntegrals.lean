module

public import ANNS.ChapterI.CompactHermitianComparison

/-! # Integrated comparison for Hermitian metrics and positive densities

These are actual integrals of the fiber metrics on continuous sections,
with uniformly derived constants on a compact base. Positive continuous
density changes include the ratio of smooth positive volume densities.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Topology Bundle MeasureTheory
open scoped Bundle Classical

namespace ANNS.HermitianMetric.ContinuousMetric

variable {X F : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : X → Type*} [∀ x,NormedAddCommGroup (E x)] [∀ x,NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    (g h : ContinuousMetric F E) (μ : Measure X) [IsFiniteMeasure μ]

def densityIntegral (ρ : X → ℝ) (s : ∀ x,E x) : ℝ := ∫ x,g.densityEnergy ρ s x ∂μ

omit [NormedAddCommGroup F] [NormedSpace ℂ F] [FiberBundle F E] [VectorBundle ℂ F E]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] in
theorem densityEnergy_integrable {ρ : X → ℝ} (hρ : Continuous ρ) {s : ∀ x,E x}
    (hs : Continuous (fun x ↦ (⟨x,s x⟩ : TotalSpace F E))) : Integrable (g.densityEnergy ρ s) μ :=
  (g.densityEnergy_continuous hρ hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiberBundle F E] [VectorBundle ℂ F E]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] in
theorem densityIntegral_nonneg {ρ : X → ℝ} (hρ : ∀ x,0 ≤ ρ x) (s : ∀ x,E x) :
    0 ≤ g.densityIntegral μ ρ s := integral_nonneg (g.densityEnergy_nonneg hρ s)

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiberBundle F E] [VectorBundle ℂ F E]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] in
theorem densityIntegral_eq (ρ : X → ℝ) (s : ∀ x,E x) :
    g.densityIntegral μ ρ s=∫ x,ρ x*((g.form x).inner (s x) (s x)).re ∂μ := by
  unfold densityIntegral
  simp only [g.densityEnergy_eq]

theorem densityIntegral_comparison {ρ σ : X → ℝ} (hρ : Continuous ρ) (hσ : Continuous σ)
    (hρpos : ∀ x,0 < ρ x) (hσpos : ∀ x,0 < σ x) :
    ∃ c d : ℝ,0 < c ∧ 0 < d ∧ ∀ s : ∀ x,E x,
      Continuous (fun x ↦ (⟨x,s x⟩ : TotalSpace F E)) →
      g.densityIntegral μ ρ s ≤ c*h.densityIntegral μ σ s ∧
      h.densityIntegral μ σ s ≤ d*g.densityIntegral μ ρ s := by
  obtain ⟨c,hc,hb⟩ := g.densityEnergy_compact_le h isCompact_univ hρ.continuousOn hσ.continuousOn
    (fun x _ ↦ hσpos x)
  obtain ⟨d,hd,hb'⟩ := h.densityEnergy_compact_le g isCompact_univ hσ.continuousOn hρ.continuousOn
    (fun x _ ↦ hρpos x)
  refine ⟨c,d,hc,hd,?_⟩
  intro s hs
  constructor
  · change (∫ x,g.densityEnergy ρ s x ∂μ) ≤ c*∫ x,h.densityEnergy σ s x ∂μ
    rw [← integral_const_mul]
    exact integral_mono (g.densityEnergy_integrable μ hρ hs)
      ((h.densityEnergy_integrable μ hσ hs).const_mul c) (fun x ↦ hb s x (mem_univ x))
  · change (∫ x,h.densityEnergy σ s x ∂μ) ≤ d*∫ x,g.densityEnergy ρ s x ∂μ
    rw [← integral_const_mul]
    exact integral_mono (h.densityEnergy_integrable μ hσ hs)
      ((g.densityEnergy_integrable μ hρ hs).const_mul d) (fun x ↦ hb' s x (mem_univ x))

def integralNorm (ρ : X → ℝ) (s : ∀ x,E x) : ℝ := Real.sqrt (g.densityIntegral μ ρ s)

theorem integralNorm_comparison {ρ σ : X → ℝ} (hρ : Continuous ρ) (hσ : Continuous σ)
    (hρpos : ∀ x,0 < ρ x) (hσpos : ∀ x,0 < σ x) :
    ∃ c d : ℝ,0 < c ∧ 0 < d ∧ ∀ s : ∀ x,E x,
      Continuous (fun x ↦ (⟨x,s x⟩ : TotalSpace F E)) →
      g.integralNorm μ ρ s ≤ c*h.integralNorm μ σ s ∧
      h.integralNorm μ σ s ≤ d*g.integralNorm μ ρ s := by
  obtain ⟨c,d,hc,hd,hb⟩ := g.densityIntegral_comparison h μ hρ hσ hρpos hσpos
  refine ⟨Real.sqrt c,Real.sqrt d,Real.sqrt_pos.mpr hc,Real.sqrt_pos.mpr hd,?_⟩
  intro s hs
  have h := hb s hs
  constructor
  · change Real.sqrt _ ≤ Real.sqrt c*Real.sqrt _
    rw [← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt h.1
  · change Real.sqrt _ ≤ Real.sqrt d*Real.sqrt _
    rw [← Real.sqrt_mul hd.le]
    exact Real.sqrt_le_sqrt h.2

end ANNS.HermitianMetric.ContinuousMetric
