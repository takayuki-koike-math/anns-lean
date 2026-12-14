module

public import ANNS.ChapterI.CoordinateLocalLp

/-! # Coordinate changes on actual measurable and local Lp equivalence classes

These are complex linear equivalences of mathlib's AEEqFun quotients. Their
well-definedness and local Lp restrictions use the proved Jacobian formula.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped ENNReal

namespace ANNS.CoordinateMeasureChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (e : OpenPartialHomeomorph E E)

def pullbackLM (hψ : DifferentiableOn ℝ e.symm e.target) :
    (E →ₘ[μ.restrict e.target] ℂ) →ₗ[ℂ] (E →ₘ[μ.restrict e.source] ℂ) where
  toFun f := f.compQuasiMeasurePreserving e (quasiMeasurePreserving μ e hψ)
  map_add' f g := by
    induction f using AEEqFun.induction_on with | H f hf =>
      induction g using AEEqFun.induction_on with | H g hg =>
        simp only [AEEqFun.mk_add_mk,AEEqFun.compQuasiMeasurePreserving_mk]
        rfl
  map_smul' a f := by
    induction f using AEEqFun.induction_on with | H f hf =>
      simp only [AEEqFun.smul_mk,AEEqFun.compQuasiMeasurePreserving_mk]
      rfl

theorem pullback_coe (hψ : DifferentiableOn ℝ e.symm e.target)
    (f : E →ₘ[μ.restrict e.target] ℂ) :
    pullbackLM μ e hψ f =ᵐ[μ.restrict e.source] f ∘ e :=
  AEEqFun.coeFn_compQuasiMeasurePreserving f (quasiMeasurePreserving μ e hψ)

theorem pullback_symm (hφ : DifferentiableOn ℝ e e.source)
    (hψ : DifferentiableOn ℝ e.symm e.target) (f : E →ₘ[μ.restrict e.source] ℂ) :
    pullbackLM μ e hψ (pullbackLM μ e.symm hφ f)=f := by
  apply AEEqFun.ext
  apply (pullback_coe μ e hψ _).trans
  apply ((quasiMeasurePreserving μ e hψ).ae_eq_comp (pullback_coe μ e.symm hφ f)).trans
  filter_upwards [ae_restrict_mem e.open_source.measurableSet] with x hx
  exact congrArg f (e.left_inv hx)

/-- The canonical coordinate isomorphism on measurable a.e. classes. -/
def pullbackEquiv (hφ : DifferentiableOn ℝ e e.source)
    (hψ : DifferentiableOn ℝ e.symm e.target) :
    (E →ₘ[μ.restrict e.target] ℂ) ≃ₗ[ℂ] (E →ₘ[μ.restrict e.source] ℂ) where
  toLinearMap := pullbackLM μ e hψ
  invFun := pullbackLM μ e.symm hφ
  left_inv := pullback_symm μ e.symm hψ hφ
  right_inv := pullback_symm μ e hφ hψ

theorem pullback_mem_localLp_iff (hφ : ContDiffOn ℝ 1 e e.source)
    (hψ : ContDiffOn ℝ 1 e.symm e.target) (p : ℝ≥0∞) (f : E →ₘ[μ.restrict e.target] ℂ) :
    pullbackLM μ e (hψ.differentiableOn one_ne_zero) f ∈ LocalLp.classes p μ e.source ↔
      f ∈ LocalLp.classes p μ e.target :=
  (LocalLp.on_congr (pullback_coe μ e (hψ.differentiableOn one_ne_zero) f)).trans
    (localLp_comp_iff μ e hφ hψ)

/-- The same canonical coordinate isomorphism restricts to local Lp, including p = infinity. -/
def pullbackLpEquiv (hφ : ContDiffOn ℝ 1 e e.source)
    (hψ : ContDiffOn ℝ 1 e.symm e.target) (p : ℝ≥0∞) :
    LocalLp.classes p μ e.target ≃ₗ[ℂ] LocalLp.classes p μ e.source := by
  let q := pullbackEquiv μ e (hφ.differentiableOn one_ne_zero) (hψ.differentiableOn one_ne_zero)
  apply q.ofSubmodules (LocalLp.classes p μ e.target) (LocalLp.classes p μ e.source)
  apply Submodule.ext
  intro f
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact (pullback_mem_localLp_iff μ e hφ hψ p g).mpr hg
  · intro hf
    refine ⟨q.symm f,?_,q.apply_symm_apply f⟩
    apply (pullback_mem_localLp_iff μ e hφ hψ p (q.symm f)).mp
    change q (q.symm f) ∈ LocalLp.classes p μ e.source
    rwa [q.apply_symm_apply]

end ANNS.CoordinateMeasureChange
