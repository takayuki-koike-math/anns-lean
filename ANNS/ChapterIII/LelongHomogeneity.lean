module

public import ANNS.ChapterIII.RateInvariance

/-! # ANNS III.2.102. Homogeneity for positive factors and monotonicity for bounded domination -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

theorem scale_le (hc : 0 < c) (a : WithBot ℝ) (q : ℝ) :
    scale c a ≤ (↑(c*q) : WithBot ℝ) ↔ a ≤ (q : WithBot ℝ) := by
  cases a with
  | bot => exact iff_of_true bot_le bot_le
  | coe z =>
    change (↑(c*z) : WithBot ℝ) ≤ _ ↔ _
    rw [WithBot.coe_le_coe,WithBot.coe_le_coe,mul_le_mul_iff_right₀ hc]

theorem scaled_rate (hc : 0 < c) :
    Rate (scale c ∘ u) x (c*b) ↔ Rate u x b := by
  constructor
  · rintro ⟨K,hK⟩
    refine ⟨K/c,?_⟩
    filter_upwards [hK] with y hy
    apply (scale_le hc _ _).mp
    rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hc.ne']
    exact hy
  rintro ⟨K,hK⟩
  refine ⟨c*K,?_⟩
  filter_upwards [hK] with y hy
  rw [Function.comp_apply,mul_assoc,← mul_add]
  exact (scale_le hc _ _).mpr hy

variable [NormedSpace ℂ E]

theorem Valid.scaled (h : Valid u x) (hc : 0 < c) : Valid (scale c ∘ u) x := by
  obtain ⟨D,ho,hx,hu,hd⟩ := h
  refine ⟨D,ho,hx,hu.scale_pos hc ho,hd.trans (closure_mono ?_)⟩
  intro y hy
  change scale c (u y) ≠ ⊥
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hy
  rw [← ha]
  exact WithBot.coe_ne_bot (a := c*a)

variable [Nontrivial E]

theorem scaled (hu : Valid u x) (hc : 0 < c) :
    number (scale c ∘ u) x = c * number u x := by
  have hh := hu.scaled hc
  apply le_antisymm
  · rw [mul_comm,← div_le_iff₀ hc,← hu.iff,← scaled_rate hc,mul_div_cancel₀ _ hc.ne']
    exact hh.attained
  rw [← hh.iff,scaled_rate hc]
  exact hu.attained

theorem Dominated.antitone (h : Dominated u v x) (hu : Valid u x) (hv : Valid v x) :
    number v x ≤ number u x := by
  obtain ⟨M,hM⟩ := h
  exact hu.iff.mp (hv.attained.of_le hM)

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
