module

public import ANNSUedaBridge.HermanFractionNear

/-! # ANNS III.3.11. Regularity away from the two marked points. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem PeriodData.ratio_regular (h : PeriodData A d r F J) (i : InAnnulus r w)
    (p : offMarks (markRadius A d) w) : AnalyticAt ℂ (rotationRatio A d F J) w := by
  have e := h.factor_reg i p
  have j (f : ℂ → ℂ) (v : AnalyticAt ℂ f w) :
      AnalyticAt ℂ (fun z => discTerm (markRadius A d) (stepFactor A d F J z) (f z)) w :=
    (((e.sub analyticAt_const).mul analyticAt_const).mul
      (v.add analyticAt_const)).div_const
  exact (e.add (j _ (analyticAt_id.inv i.ne))).div
    (analyticAt_const.sub (j _ analyticAt_id)) (term_den_ne (h.term_small _ i.norm))

theorem punctured_away (a w : ℂ) : ∀ᶠ z in 𝓝[≠] w, z ≠ a := by
  by_cases h : w = a
  · subst w;exact eventually_mem_nhdsWithin
  exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds

theorem eventually_offMarks (p : a ≠ 0) (w : ℂ) : ∀ᶠ z in 𝓝[≠] w, offMarks a z := by
  filter_upwards [punctured_away (-a) w,punctured_away (-1/a) w] with z h l
  refine ⟨fun e => h (eq_neg_of_add_eq_zero_left e),fun e => l ?_⟩
  rw [eq_div_iff p]
  linear_combination e
end Herman
end
end ANNS.ChapterIII.Dynamics
