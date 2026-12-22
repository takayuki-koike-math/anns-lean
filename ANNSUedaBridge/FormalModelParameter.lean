module

public import ANNSUedaBridge.FormalModelReciprocal

/-! # ANNS IV.7.4. Pulling the generator back in the chosen chart and on overlaps. -/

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


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open ANNS.ChapterIII.SmallCycles SmoothCurve
open Infinitesimal Ueda.Formal Ueda.Geometry
namespace Data
variable (S : Data) (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
variable {n m : ℕ} {a b : ℂ} {x : S.Surface}
variable {p : S.center}

variable (hi : p.val ∈ (S.chart a).source) (hj : p.val ∈ (S.chart b).source)

/-- A defining function on the linear model, viewed in its analytic local ring. -/
def modelParam (hi : p.val ∈ (S.chart a).source) : Stalk (S.centerEquiv p).val :=
  SmoothCurve.germ S.model.cover a _ (S.carry_chart hi).1

theorem modelParam_span (hi : p.val ∈ (S.chart a).source) :
    Ideal.span {S.modelParam hi} = ideal S.model.center (S.centerEquiv p).val :=
  S.model.cover.generates a _ ⟨(S.centerEquiv p).property,(S.carry_chart hi).1⟩

theorem toModel_param (n : ℕ) :
    (S.toModel (S.approx ha n) hi).pull (S.modelParam hi) =
      S.inputAt hu ha n p.property hi := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  let B := S.approx ha n
  change ∀ᶠ x in 𝓝ˢ ({p.val} : Set S.Surface), S.model.wcoord a
    (S.stripLift S.model a B.e x) = B.e (S.wcoord a x)
  rw [nhdsSet_singleton]
  filter_upwards [S.transverse_box hi (S.carry_chart hi).1 (S.carry_chart hi).2
    (B.regular _ B.zero) B.fixed] with x hx
  exact S.model.wcoord_point hx

theorem toModel_other (n : ℕ) :
    (S.toModel (S.approx ha n) hj).pull (S.modelParam hi) =
      scalar p.val (S.factor (S.chart a p.val) (S.chart b p.val)) *
        S.inputAt hu ha n p.property hj := by
  let B := S.approx ha n
  let F := S.toModel B hj
  have hi' := (S.carry_chart hi).1
  have hj' := (S.carry_chart hj).1
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  change ∀ᶠ x in 𝓝ˢ ({p.val} : Set S.Surface), S.model.wcoord a (F.f x) =
    S.factor (S.chart a p.val) (S.chart b p.val) * B.e (S.wcoord b x)
  rw [nhdsSet_singleton]
  filter_upwards [F.tends.eventually
      (((S.model.chart a).open_source.inter (S.model.chart b).open_source).mem_nhds ⟨hi',hj'⟩),
    F.tends.eventually (S.model.index_locally hi' hj'),
    S.transverse_box hj hj' (S.carry_chart hj).2 (B.regular _ B.zero) B.fixed] with x hx he ht
  have hk : S.index (S.model.chart a (F.f x)) (S.model.chart b (F.f x)) =
      S.index (S.chart a p.val) (S.chart b p.val) := by
    rw [(S.carry_chart hi).2,(S.carry_chart hj).2] at he
    exact he
  apply (S.model_relation (S.model.chart_related hx.1 hx.2)).trans
  unfold factor
  rw [hk]
  exact congrArg (_ * ·) (S.model.wcoord_point ht)

end Data

end
end ANNS.ChapterIV.Suspension
