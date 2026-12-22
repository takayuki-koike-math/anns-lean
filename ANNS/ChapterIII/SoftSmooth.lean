module

public import ANNS.ChapterIII.SoftOrder

/-! # ANNS III.2.113, 135. Smoothness of the finite maximum by implicit differentiation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open ANNS.RegularizedMax Set Function Filter Topology
open scoped ContDiff Topology Classical

variable {ι : Type} [Fintype ι]

theorem real_isInvertible {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  have he (x : ℝ) : L x = x * L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul x (1 : ℝ)
  have hi : Injective L := by
    intro x y hxy
    rw [he x, he y] at hxy
    exact mul_right_cancel₀ h hxy
  have hs : Surjective L := by
    intro y
    exact ⟨y / L 1, (he _).trans (div_mul_cancel₀ _ h)⟩
  exact ⟨ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs), rfl⟩

theorem level_deriv (j : ℕ) (u : ι → ℝ) (s : ℝ) :
    HasDerivAt (level j u)
      (∑ i, deriv ramp (2 + speed j * (u i - s)) * (speed j * -1)) s := by
  unfold level
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := ((hasDerivAt_id' s).const_sub (u i)).const_mul (speed j)
  exact (ramp_contDiff.differentiable (by simp) _).hasDerivAt.comp s (h.const_add 2)

theorem level_deriv_neg {j : ℕ} {u : ι → ℝ} {s : ℝ} (h : 0 < level j u s) :
    deriv (level j u) s < 0 := by
  obtain ⟨k, hk⟩ := level_has_pos h
  rw [(level_deriv j u s).deriv]
  have hn : speed j * -1 < 0 := by linarith [speed_pos j]
  apply lt_of_lt_of_eq _ (Finset.sum_const_zero (s := (Finset.univ : Finset ι)) (M := ℝ))
  exact Finset.sum_lt_sum
    (fun i _ => mul_nonpos_of_nonneg_of_nonpos ramp_mono.deriv_nonneg hn.le)
    ⟨k, Finset.mem_univ _, mul_neg_of_pos_of_neg (ramp_deriv_pos hk) hn⟩

theorem level_invertible {j : ℕ} {u : ι → ℝ} {s : ℝ} (h : 0 < level j u s) :
    ((fderiv ℝ (fun z : (ι → ℝ) × ℝ => level j z.1 z.2) (u,s)).comp
      (ContinuousLinearMap.inr ℝ (ι → ℝ) ℝ)).IsInvertible := by
  let F := fun z : (ι → ℝ) × ℝ => level j z.1 z.2
  let R := ContinuousLinearMap.inr ℝ (ι → ℝ) ℝ
  have hR : HasFDerivAt (fun t : ℝ => (u,t)) R s := by
    simpa [R, ContinuousLinearMap.inr_apply] using R.hasFDerivAt (x := s) |>.const_add (u,0)
  have hF : HasFDerivAt F (fderiv ℝ F (u,s)) (u,s) :=
    ((level_smooth j).differentiable (by simp) _).hasFDerivAt
  have hd : HasFDerivAt (level j u) ((fderiv ℝ F (u,s)).comp R) s := hF.comp s hR
  apply real_isInvertible
  exact hd.hasDerivAt.deriv ▸ (level_deriv_neg h).ne

variable [Nonempty ι]

theorem softMax_smooth (j : ℕ) : ContDiff ℝ ∞ (softMax (ι := ι) j) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  have hc := (level_smooth j).contDiffAt (x := (u,softMax j u))
  have hi := level_invertible (lt_of_lt_of_le zero_lt_one (level_eq j u).ge)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  apply (hc.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq
  filter_upwards [hc.eventually_apply_implicitFunction hn hi] with v hv
  exact softMax_eq (hv.trans (level_eq j u))

end ANNS.ChapterIII.MetricRegularization

