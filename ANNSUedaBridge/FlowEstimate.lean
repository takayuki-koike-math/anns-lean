module

public import ANNSUedaBridge.FlowPeriod

/-! # ANNS V.3.6. A lower bound on the time needed to leave a small transverse disk. -/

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
open Metric Pseudoconvexity
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}

theorem multiplier_bound (hu : ‖S.μ‖ = 1) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ w in 𝓝 (0:ℂ), ‖S.f w‖ ≤ Real.exp δ * ‖w‖ := by
  have hr : Tendsto (fun w => S.f w / w) (𝓝[≠] 0) (𝓝 S.μ) := by
    apply (S.germ.regular 0 S.germ.zero).differentiableAt.hasDerivAt.tendsto_slope.congr'
    exact Eventually.of_forall fun z => by rw [slope_def_field,S.germ.fixed,sub_zero,sub_zero]
  have hs := hr.norm.eventually (gt_mem_nhds (hu.trans_lt (Real.one_lt_exp_iff.mpr hd)))
  rw [eventually_nhdsWithin_iff] at hs
  filter_upwards [hs] with w hw
  by_cases hn : w = 0
  · subst w
    simp only [show S.f 0 = 0 from S.germ.fixed,norm_zero,mul_zero,le_refl]
  have he : ‖S.f w / w‖ < _ := hw hn
  rw [norm_div] at he
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hn)).mp he).le

theorem transit (hu : ‖S.μ‖ = 1) (hR : 0 < R) (h : S.Core U R)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, ∀ w : ℂ, Real.exp (δ*n)*‖w‖ < r →
      ∀ z, S.Row z → S.Pass U n z w := by
  obtain ⟨r,hr,ht⟩ := Metric.eventually_nhds_iff_ball.mp
    ((S.multiplier_bound hu hd).and (ball_mem_nhds (0:ℂ) hR))
  have aux (n : ℕ) (w : ℂ) (hw : Real.exp (δ*n)*‖w‖ < r) :
      S.Admits n w ∧ ‖S.orbit n w‖ ≤ Real.exp (δ*n)*‖w‖ ∧ ‖S.orbit n w‖ ≤ R := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,Real.exp_zero,one_mul] at hw ⊢
      have hv : ‖w‖ ≤ R := le_of_lt (by simpa using (ht w (by simpa using hw)).2)
      refine ⟨fun m hm => ?_,le_rfl,hv⟩
      obtain rfl := Nat.eq_zero_of_le_zero hm
      exact (h w hv).1
    | succ n ih =>
      rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add,mul_comm (Real.exp _),mul_assoc] at hw ⊢
      have hw' : Real.exp (δ*n)*‖w‖ < r := lt_of_le_of_lt
        (le_mul_of_one_le_left (by positivity) (Real.one_lt_exp_iff.mpr hd).le) hw
      obtain ⟨ha,hb,_⟩ := ih hw'
      have hc := (ht (S.orbit n w) (by simpa using lt_of_le_of_lt hb hw')).1
      have he := hc.trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
      have hq : ‖S.f (S.orbit n w)‖ ≤ R :=
        le_of_lt (by simpa using (ht _ (show S.f (S.orbit n w) ∈ ball (0:ℂ) r by
          simpa using lt_of_le_of_lt he hw)).2)
      rw [orbit_succ]
      exact ⟨ha.next (h _ hq).1,he,hq⟩
  refine ⟨r,hr,fun n w hw z hz => ?_⟩
  obtain ⟨ha,_,hb⟩ := aux n w hw
  exact ⟨ha,(h _ hb).2 z hz⟩

end Data

end
end ANNS.ChapterIV.Suspension
