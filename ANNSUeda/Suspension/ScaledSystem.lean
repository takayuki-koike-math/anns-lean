module

public import ANNSUeda.Suspension.UnitGauge

/-! # ANNS IV.7. A fixed unitary comparison for all multipliers. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open SmoothCurve

def weight (a : ℂ) (x : S.Surface) : ℂ := S.scale (S.chart a x).1

theorem weight_hol (a : ℂ) :
    ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (S.weight a) (S.chart a).source := by
  intro x hx
  have hl : ContDiffAt ℂ ∞ (S.scale ∘ Prod.fst : ℂ × ℂ → ℂ) (S.chart a x) :=
    (S.scale_hol _).contDiffAt.comp _ contDiffAt_fst
  exact hl.contMDiffAt.comp_contMDiffWithinAt x (S.chart_hol a x hx)

theorem weight_ne (a : ℂ) (x : S.Surface) : S.weight a x ≠ 0 := S.scale_ne _

def scaled : System S.center ℂ univ where
  ambient_isOpen := isOpen_univ
  domain a := (S.chart a).source
  isOpen a := (S.chart a).open_source
  subordinate _ := subset_univ _
  covers := S.cover.covers
  coord a x := S.weight a x * S.wcoord a x
  holomorphic a := (S.weight_hol a).mul (S.wcoord_hol a)
  zero_iff a x hx := by
    rw [mul_eq_zero,or_iff_right (S.weight_ne a x)]
    exact (S.chart_center hx).symm
  generates a x hx := by
    let b := Ueda.Main.scalarPointGerm _ (S.chart a).open_source (S.weight a)
      (S.weight_hol a) x hx.2
    have hb : IsUnit b :=
      Ueda.isUnit_holomorphicAlong_of_value_ne_zero _ x b (S.weight_ne a x)
    change Ideal.span {b * SmoothCurve.germ S.cover a x hx.2} = _
    rw [Ideal.span_singleton_mul_left_unit hb]
    exact S.cover.generates _ _ hx
  transition a b x := S.twisted (S.chart a x) (S.chart b x)
  locally_constant a b := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    exact continuous_subtypeVal.continuousAt.eventually
      (S.twisted_locally (a := a) (b := b) x.property.1 x.property.2)
  unit_norm _ _ _ hx := S.twisted_norm (S.chart_related hx.1 hx.2)
  cocycle _ _ _ _ hx := S.twisted_mul (S.chart_window hx.1.1) (S.chart_window hx.2)
    (S.chart_related hx.1.1 hx.1.2) (S.chart_related hx.1.2 hx.2)

theorem scaled_law (a b : ℂ) (x : S.Surface) :
    S.scaled.transition a b x * S.weight b x =
      S.weight a x * S.factor (S.chart a x) (S.chart b x) :=
  S.twisted_law _ _

theorem scaled_model_linear : S.model.scaled.Linear := by
  intro a b x hx
  have e := S.model_relation (S.model.chart_related hx.1 hx.2)
  have e' : S.model.wcoord a x = S.model.factor (S.model.chart a x) (S.model.chart b x) *
      S.model.wcoord b x := by
    unfold factor
    rw [S.model_multiplier]
    exact e
  change S.model.weight a x * S.model.wcoord a x =
    S.model.scaled.transition a b x * (S.model.weight b x * S.model.wcoord b x)
  rw [e',← mul_assoc,← mul_assoc,S.model.scaled_law]

end Data

end
end ANNS.ChapterIV.Suspension
