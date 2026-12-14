module

public import ANNS.ChapterI.EllipticCompactRemainder

/-! # Failure of coercivity produces a normalized concentrating sequence
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology

namespace ANNS.EllipticEstimate

variable {S V W H : Type*} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup H] [NormedSpace ℂ H]


def Concentration (J : S →ₗ[ℂ] V) (L : V →L[ℂ] W) (E : S → ℝ) : Prop :=
  ∀ f : ℕ → S,(∀ t,‖J (f t)‖ ≤ 1) → Tendsto (fun t ↦ L (J (f t))) atTop (𝓝 0) →
    ∃ y : ℕ → ℝ,(∀ t,0 ≤ y t) ∧ Tendsto (fun t ↦ E (f t) - y t) atTop (𝓝 0) ∧
      (Tendsto y atTop (𝓝 0) → Tendsto (fun t ↦ J (f t)) atTop (𝓝 0))

def invScale (t : ℕ) : ℝ := 1 / ((t:ℝ)+1)

theorem invScale_pos (t : ℕ) : 0 < invScale t := by unfold invScale; positivity
theorem invScale_le (t : ℕ) : invScale t ≤ 1 := by
  unfold invScale
  exact (div_le_one (by positivity)).mpr (by simp)
theorem invScale_tendsto : Tendsto invScale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem bad_family (J : S →ₗ[ℂ] V) (R : V →L[ℂ] H) (E : S → ℝ) (hi : Injective J)
    (hE : ∀ s (c : ℝ),E ((c:ℂ) • s) = c^2 * E s)
    (hn : ∀ c : ℝ,0 < c → ∀ D : ℝ,0 < D → ∃ s : S,
      E s + D * ‖R (J s)‖^2 < c * ‖J s‖^2) :
    ∃ g : ℕ → S,(∀ t,‖J (g t)‖ = 1) ∧
      ∀ t,E (g t) + (invScale t ^ 2)⁻¹ * ‖R (J (g t))‖^2 ≤ invScale t := by
  choose f hf using fun t ↦ hn _ (invScale_pos t) _ (inv_pos.mpr (pow_pos (invScale_pos t) 2))
  have hp (t) : 0 < ‖J (f t)‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hv := hi (hz.trans (map_zero J).symm)
    have h₀ : E 0 = 0 := by simpa using hE 0 0
    have h := hf t
    simp [hv,h₀] at h
  let g := fun t ↦ ((‖J (f t)‖⁻¹ : ℝ) : ℂ) • f t
  have hg (t) : ‖J (g t)‖ = 1 := by
    simp only [g,map_smul,norm_smul,Complex.norm_of_nonneg (inv_pos.mpr (hp t)).le,
      inv_mul_cancel₀ (hp t).ne']
  refine ⟨g,hg,fun t ↦ ?_⟩
  have h := mul_le_mul_of_nonneg_left (hf t).le (sq_nonneg ‖J (f t)‖⁻¹)
  rw [mul_left_comm _ (invScale t) _,← mul_pow,inv_mul_cancel₀ (hp t).ne',one_pow,mul_one] at h
  simp only [g,hE,map_smul,norm_smul,Complex.norm_of_nonneg (inv_pos.mpr (hp t)).le,mul_pow]
  exact le_trans (le_of_eq (by ring)) h

end ANNS.EllipticEstimate
