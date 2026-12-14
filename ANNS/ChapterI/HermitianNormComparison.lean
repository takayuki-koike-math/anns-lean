module

public import ANNS.ChapterI.HermitianMetric
public import ANNS.ChapterI.LocalNormComparison

/-! # Actual Hermitian metrics have locally uniformly equivalent norms

The metrics are continuous positive-definite Hermitian forms on the actual
bundle. Trivialization and compactness of the model unit sphere provide the
comparison constants; no local-equivalence premise is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle
open scoped Bundle ComplexConjugate

namespace ANNS.HermitianMetric.ContinuousMetric

variable {X F : Type*}
    {E : X → Type*} [∀ x,NormedAddCommGroup (E x)] [∀ x,NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)]
    (g : ContinuousMetric F E)

def metricNorm (x : X) (v : E x) : ℝ := Real.sqrt ((g.form x).inner v v).re

theorem metricNorm_zero (x : X) : g.metricNorm x 0=0 := by
  let : InnerProductSpace.Core ℂ (E x) := g.form x
  let : Norm (E x) := InnerProductSpace.Core.toNorm (𝕜 := ℂ)
  exact ((g.form x).toNormedSpaceCore.norm_eq_zero_iff 0).mpr rfl

theorem metricNorm_nonneg (x : X) (v : E x) : 0 ≤ g.metricNorm x v := Real.sqrt_nonneg _

theorem metricNorm_pos (x : X) (v : E x) (hv : v ≠ 0) : 0 < g.metricNorm x v := by
  let : InnerProductSpace.Core ℂ (E x) := g.form x
  let : Norm (E x) := InnerProductSpace.Core.toNorm (𝕜 := ℂ)
  exact lt_of_le_of_ne (g.metricNorm_nonneg x v)
    (fun he ↦ hv (((g.form x).toNormedSpaceCore.norm_eq_zero_iff v).mp he.symm))

theorem metricNorm_smul (x : X) (a : ℂ) (v : E x) :
    g.metricNorm x (a • v)=‖a‖ * g.metricNorm x v := by
  let : InnerProductSpace.Core ℂ (E x) := g.form x
  let : Norm (E x) := InnerProductSpace.Core.toNorm (𝕜 := ℂ)
  exact (g.form x).toNormedSpaceCore.norm_smul a v

theorem metricNorm_continuous : Continuous (fun z : TotalSpace F E ↦ g.metricNorm z.proj z.snd) := by
  have hd : Continuous (fun z : TotalSpace F E ↦
      (⟨z.proj,(z.snd,z.snd)⟩ : TotalSpace (F × F) (E ×ᵇ E))) :=
    (FiberBundle.Prod.isInducing_diag F E F E).continuous_iff.mpr
      (continuous_id.prodMk continuous_id)
  exact Real.continuous_sqrt.comp (Complex.continuous_re.comp (g.continuous_form.comp hd))

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiberBundle F E] [VectorBundle ℂ F E]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F E → X)) [MemTrivializationAtlas e]

def coordinateNorm (x : e.baseSet) (v : F) : ℝ := g.metricNorm x.val (e.symmₗ ℂ x.val v)

theorem coordinateNorm_continuous :
    Continuous (fun z : e.baseSet × F ↦ g.coordinateNorm e z.1 z.2) := by
  have hc := g.metricNorm_continuous.comp (e.continuousOn_symm.comp_continuous
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
    (fun z : e.baseSet × F ↦ ⟨z.1.property,mem_univ _⟩))
  exact hc.congr (fun z ↦ by simp only [Function.comp_apply,coordinateNorm,
    e.symmₗ_apply (R := ℂ) z.1.property])

theorem coordinateNorm_zero (x : e.baseSet) : g.coordinateNorm e x 0=0 := by
  simp only [coordinateNorm,map_zero,metricNorm_zero]

theorem coordinateNorm_pos (x : e.baseSet) (v : F) (hv : v ≠ 0) : 0 < g.coordinateNorm e x v := by
  apply g.metricNorm_pos
  intro he
  have hh := congrArg (e.linearMapAt ℂ x.val) he
  rw [e.linearMapAt_symmₗ x.property,map_zero] at hh
  exact hv hh

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem coordinateNorm_real_smul (x : e.baseSet) (a : ℝ) (v : F) :
    g.coordinateNorm e x (a • v)=|a| * g.coordinateNorm e x v := by
  rw [← IsScalarTower.algebraMap_smul ℂ a v]
  simp only [coordinateNorm,map_smul,metricNorm_smul,Complex.coe_algebraMap,Complex.norm_real,Real.norm_eq_abs]

/-- Actual continuous Hermitian norms admit a uniform comparison on a chart neighborhood. -/
theorem coordinateNorm_locally_le (h : ContinuousMetric F E) (x₀ : e.baseSet) :
    ∃ U : Set e.baseSet,IsOpen U ∧ x₀ ∈ U ∧ ∃ c : ℝ,0 < c ∧
      ∀ x ∈ U,∀ v,g.coordinateNorm e x v ≤ c * h.coordinateNorm e x v :=
  LocalNormComparison.locally_uniform_bound (g.coordinateNorm e) (h.coordinateNorm e)
    (g.coordinateNorm_continuous e) (h.coordinateNorm_continuous e)
    (g.coordinateNorm_zero e) (h.coordinateNorm_zero e)
    (g.coordinateNorm_real_smul e) (h.coordinateNorm_real_smul e)
    (h.coordinateNorm_pos e) x₀

/-- Comparison on an open neighborhood in the base, for every actual fiber vector. -/
theorem metricNorm_locally_le (h : ContinuousMetric F E) (x₀ : X) :
    ∃ U : Set X,IsOpen U ∧ x₀ ∈ U ∧ ∃ c : ℝ,0 < c ∧
      ∀ x ∈ U,∀ v,g.metricNorm x v ≤ c * h.metricNorm x v := by
  let e := trivializationAt F E x₀
  have hx : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  obtain ⟨V,hV,hxV,c,hc,hcomp⟩ := g.coordinateNorm_locally_le e h ⟨x₀,hx⟩
  refine ⟨Subtype.val '' V,e.open_baseSet.isOpenMap_subtypeVal V hV,
    ⟨⟨x₀,hx⟩,hxV,rfl⟩,c,hc,?_⟩
  rintro x ⟨y,hy,rfl⟩ v
  simpa only [coordinateNorm,e.symmₗ_linearMapAt y.property] using
    hcomp y hy (e.linearMapAt ℂ y.val v)

end ANNS.HermitianMetric.ContinuousMetric
