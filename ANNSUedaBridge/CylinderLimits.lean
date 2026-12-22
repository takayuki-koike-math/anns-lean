module

public import ANNSUedaBridge.CylinderDecay

/-! # ANNS III.3.12. Asymptotic translation at the upper end. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory


theorem solve_limit (d : Decays f M) (hk : k ≠ 0) : Tendsto (solve k f) atTop (𝓝 0) := by
  obtain ⟨b,hb,C,hC⟩ : ∃ b : ℝ, 0 < b ∧ ∃ C : ℝ, ∀ y, ‖solve k f y‖ ≤ Real.exp (-b*y) * C := by
    rcases lt_or_gt_of_ne hk with h|h
    · refine ⟨1,zero_lt_one,M/(-k+1),fun y => ?_⟩
      simp only [solve,not_le.mpr h,↓reduceIte,norm_neg]
      rw [neg_mul,← mul_neg]
      exact lower_shift d.reverse (by linarith) (by norm_num) _
    · let b := min 1 (k/2)
      have hb : 0 < b := lt_min zero_lt_one (half_pos h)
      refine ⟨b,hb,M/(k + -b),fun y => ?_⟩
      simp only [solve,h.le,↓reduceIte]
      apply lower_shift d
      · linarith [show b ≤ k/2 from min_le_right _ _]
      · rw [abs_neg,abs_of_pos hb]
        exact min_le_left _ _
  have he : Tendsto (fun y => Real.exp (-b*y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_neg_of_pos hb) tendsto_id)
  exact squeeze_zero_norm hC (by simpa using he.mul_const C)

theorem Decays.integrable (d : Decays f M) : Integrable f :=
  (envelope_integral.1.const_mul M).mono' d.cont.aestronglyMeasurable (Eventually.of_forall d.le)

theorem zero_limit (d : Decays f M) : Tendsto (solve 0 f) atTop (𝓝 (∫ t, f t)) := by
  have t := tendsto_setIntegral_of_monotone (s := (Iic : ℝ → Set ℝ))
    (fun _ => measurableSet_Iic) (fun _ _ h => Iic_subset_Iic.mpr h)
    d.integrable.integrableOn
  have he : (⋃ y : ℝ, Iic y) = univ := by
    exact Set.eq_univ_of_forall fun y => mem_iUnion.mpr ⟨y,le_rfl⟩
  rw [he,setIntegral_univ] at t
  rw [show solve 0 f = fun y => ∫ x in Iic y, f x by
    ext1 y; simp [solve,lower,primitive,weighted]]
  exact t

end Renormalization
end
end ANNS.ChapterIII.Dynamics
