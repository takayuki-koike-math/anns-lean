module

public import ANNSUedaBridge.HermanFractionBound

/-! # ANNS III.3.11. Continuity at the two points over the ends of the cylinder. -/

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
theorem defect_continuous (a : ℂ) (p : w ≠ 0) : ContinuousAt (defect a) w :=
  (continuousAt_id.add continuousAt_const).mul ((continuousAt_id.inv₀ p).add continuousAt_const)

theorem PeriodData.ratio_continuous (a : PeriodData A d r F J)
    (i : ∀ᶠ z in 𝓝 w, InAnnulus r z) : ContinuousAt (rotationRatio A d F J) w := by
  have p := i.self_of_nhds
  by_cases m : offMarks (markRadius A d) w
  · exact (a.ratio_regular p m).continuousAt
  rw [ContinuousAt,a.ratio_at_mark p m,tendsto_iff_norm_sub_tendsto_zero]
  have u := (defect_continuous (markRadius A d:ℂ) p.ne).norm.tendsto.const_mul
    (40/(1-markRadius A d ^ 2))
  rw [defect_zero m p.ne,norm_zero,mul_zero] at u
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (i.mono fun _ e => a.ratio_bound e) u
end Herman
end
end ANNS.ChapterIII.Dynamics
