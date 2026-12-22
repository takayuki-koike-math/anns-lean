module

public import ANNSUedaBridge.CylinderEnds

/-! # ANNS III.3.12. Almost translational gluing, uniformly in the period. -/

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
open scoped ContDiff
open Complex


def transition (A : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  z + A + if 0 < z.im then F z else 0

theorem interpolate_shift (hA : 1 ≤ A) (F : ℂ → ℂ) (hx : |z.re| < 1/12) :
    interpolate A F (z+A) = transition A F (interpolate A F z) := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
  rw [interpolate_away (by linarith : z.re-A ≤ -2/5)]
  by_cases hy : 0 < z.im
  · rw [interpolate_top (by simp only [add_re,ofReal_re]; linarith) (by simpa)]
    simp [transition,hy]
  simp [interpolate,transition,hy]

theorem interpolate_bound (d : Decay M 0 F) (z : ℂ) :
    ‖interpolate A F z - z‖ ≤ M := by
  have hm : 0 ≤ M := by simpa using (norm_nonneg _).trans (d.bound 0 (by simp))
  by_cases hy : 0 < z.im
  · exact (interpolate_small d z).trans (mul_le_of_le_one_right hm
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.le)))
  simpa [interpolate,hy] using hm

/-- A chart for the quotient away from the central transition interval.
The estimates are on the cover, before taking the exponential. -/
structure Collar (A : ℝ) (F J : ℂ → ℂ) : Prop where
  long : 1 ≤ A
  decay : Decay (1/100000) 0 F
  near : ∀ z, ‖J z-z‖ ≤ 1/100000
  limit : ∃ c : ℂ, Tendsto (fun z => J z-z) topEnd (𝓝 c)
  reg : ∀ z : ℂ, -1/16 < z.re → z.re-A < 1/16 →
    (2 < z.im ∨ z.im < -2 ∨ z.re-A < -1) → DifferentiableAt ℂ J z
  seam : ∀ z : ℂ, |z.re| < 1/16 → J (z+A) = transition A F (J z)

theorem collar_extension : ∃ b : ℝ, 0 < b ∧ ∀ A : ℝ, 1 ≤ A →
    ∀ F : ℂ → ℂ, Decay b 3 F → ∃ J, Collar A F J := by
  obtain ⟨b,hb,ht,h⟩ := seam_tolerance (by norm_num : (0:ℝ) < 1/1000000)
  refine ⟨b,hb,fun A hA F d => ?_⟩
  obtain ⟨M,r,he,P,p⟩ := h A hA F d
  have e : Decay b 0 F := d.mono le_rfl (by norm_num)
  have hr (z : ℂ) : |(P.symm z).re-z.re| ≤ 8*(32*M) :=
    (re_sub_dist _ _).trans (by rw [dist_eq_norm]; exact p.back z)
  refine ⟨interpolate A F ∘ P.symm,hA,e.mono (by linarith) le_rfl,fun z => ?_,
    interpolate_limit e p,fun z hl hu hz => ?_,fun z hz => ?_⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (P.symm z) _).trans ?_
    exact (add_le_add (interpolate_bound e _) (p.back z)).trans (by linarith)
  · obtain ⟨hr₁,hr₂⟩ := abs_le.mp (hr z)
    obtain ⟨hi₁,hi₂⟩ := abs_le.mp ((im_sub_dist (P.symm z) z).trans
      (by rw [dist_eq_norm]; exact p.back z : dist (P.symm z) z ≤ 8*(32*M)))
    apply r.regular e p (by linarith) (by linarith)
    rcases hz with h | h | h
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  · rw [comp_apply,comp_apply,p.back_shift]
    apply interpolate_shift hA
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hz
    obtain ⟨hr₁,hr₂⟩ := abs_le.mp (hr z)
    rw [abs_lt]
    constructor <;> linarith

end Renormalization
end
end ANNS.ChapterIII.Dynamics
