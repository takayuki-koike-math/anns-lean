module

public import ANNS.ChapterI.OrientedTopFormIntegral
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! # Actual coordinate integrals agree on oriented chart overlaps

The coefficient transformation is the ordinary top-form Jacobian law.
Integral agreement is proved by change of variables, not supplied as data.
Weights supported in the overlap allow the coordinate target to be restricted
without any integrability assumption.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory

namespace ANNS.OrientedAtlasIntegral

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [MeasurableSpace E] [BorelSpace E]
    (c d : OpenPartialHomeomorph M E) (μ : Measure E)

/-- The genuine weighted coordinate integral of a top-form coefficient. -/
def chartIntegral (f : E → ℂ) (w : M → ℝ) : ℂ :=
  ∫ y in c.target,w (c.symm y) • f y ∂μ

omit [NormedSpace ℝ E] in
theorem chartIntegral_restrict_overlap (f : E → ℂ) (w : M → ℝ)
    (hw : support w ⊆ d.source) :
    chartIntegral c μ f w =
      ∫ y in (c.symm.trans d).source,w (c.symm y) • f y ∂μ := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero c.open_target.measurableSet inter_subset_left
  intro y hy
  have hz : w (c.symm y)=0 := by
    apply notMem_support.mp
    intro hn
    exact hy.2 ⟨hy.1,hw hn⟩
  rw [hz,zero_smul]

variable [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ]

/-- Localization of the top-form change-of-coordinates rule, including arbitrary measurable forms. -/
theorem chartIntegral_change (f g : E → ℂ) (w : M → ℝ)
    (hw : support w ⊆ c.source ∩ d.source)
    (hd : DifferentiableOn ℝ (c.symm.trans d) (c.symm.trans d).source)
    (hpos : ∀ y ∈ (c.symm.trans d).source,0 < (fderiv ℝ (c.symm.trans d) y).det)
    (hfg : ∀ y ∈ (c.symm.trans d).source,
      f y=(fderiv ℝ (c.symm.trans d) y).det • g (c.symm.trans d y)) :
    chartIntegral c μ f w=chartIntegral d μ g w := by
  rw [chartIntegral_restrict_overlap c d μ f w (fun x hx ↦ (hw hx).2),
    chartIntegral_restrict_overlap d c μ g w (fun x hx ↦ (hw hx).1)]
  change (∫ y in (c.symm.trans d).source,w (c.symm y) • f y ∂μ)=
    ∫ z in (c.symm.trans d).target,w (d.symm z) • g z ∂μ
  rw [integral_target_eq_integral_abs_det_fderiv_smul μ
    (fun y hy ↦ ((hd y hy).differentiableAt
      ((c.symm.trans d).open_source.mem_nhds hy)).hasFDerivAt)]
  apply setIntegral_congr_fun (c.symm.trans d).open_source.measurableSet
  intro y hy
  have hinv : d.symm (c.symm.trans d y)=c.symm y := d.left_inv hy.2
  dsimp only
  rw [hinv,hfg y hy,abs_of_pos (hpos y hy)]
  exact smul_comm _ _ _

end ANNS.OrientedAtlasIntegral
