module

public import ANNS.ChapterIII.UedaPoleLimits

/-! # ANNS V.4.6. Sign criterion without a phase convergence hypothesis -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open Filter Set Wirtinger Levi
open scoped Topology ContDiff ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} {s χ : E → ℝ} {t ε : ℝ}
variable {l p : Filter E} {N : E → E} {T : E} {a b θ : ℂ}

/-- The quantity controlling both signs in the determinant test. -/
def balance (b : ℂ) (χ : E → ℝ) (x T : E) (t ε : ℝ) : ℝ :=
  (2*t-1)*‖b‖^2 + ε*(levi (rc χ) x T T).re

namespace PoleLimits

theorem diagonal (h : PoleLimits l x f N T a b) (hc : ContDiffAt ℝ 2 χ x) (t ε : ℝ) :
    Tendsto (fun y => (entry (modulus f) χ t ε y (N y) (N y)).re) l (𝓝 (t^2)) := by
  apply unit_limit (w := fun y => phase (f y)) (h.nonzero.mono fun _ hy => phase_unit hy)
  intro θ _ p hp hw
  have hd := (h.leading hc t ε hp hw).1
  rw [normal_value,← Complex.ofReal_pow] at hd
  simpa only [Function.comp_def,Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp hd

theorem det (h : PoleLimits l x f N T a b) (hc : ContDiffAt ℝ 2 χ x) (t ε : ℝ) :
    Tendsto (fun y => determinant (modulus f) χ t ε y (N y) T) l
      (𝓝 (t^2 * balance b χ x T t ε)) := by
  apply unit_limit (w := fun y => phase (f y)) (h.nonzero.mono fun _ hy => phase_unit hy)
  intro θ hθ p hp hw
  obtain ⟨hn,hc',ht⟩ := h.leading hc t ε hp hw
  exact minor_limit t ε hθ hn hc' ht

theorem positive (h : PoleLimits l x f N T a b) (hc : ContDiffAt ℝ 2 χ x)
    (ht : 0 < t) (hb : 0 < balance b χ x T t ε) :
    ∀ᶠ y in l, positiveAt (perturbed (modulus f) χ t ε) y := by
  have hn := (h.diagonal hc t ε).eventually (lt_mem_nhds (sq_pos_of_pos ht))
  have hd := (h.det hc t ε).eventually (lt_mem_nhds (mul_pos (sq_pos_of_pos ht) hb))
  filter_upwards [h.smooth,h.nonzero,(hc.eventually (by simp)).filter_mono h.near,
    h.span,hn,hd] with y hy hz hχ hs hn' hd'
  exact frame_positive (smooth_modulus hy) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))
    hχ hs hn' hd'

theorem negative (h : PoleLimits l x f N T a b) (hc : ContDiffAt ℝ 2 χ x)
    (ht : 0 < t) (hb : balance b χ x T t ε < 0) :
    ∀ᶠ y in l, negativeAt (perturbed (modulus f) χ t ε) y := by
  have hn := (h.diagonal hc t ε).eventually (lt_mem_nhds (sq_pos_of_pos ht))
  have hd := (h.det hc t ε).eventually (gt_mem_nhds (mul_neg_of_pos_of_neg (sq_pos_of_pos ht) hb))
  filter_upwards [h.smooth,h.nonzero,(hc.eventually (by simp)).filter_mono h.near,
    hn,hd] with y hy hz hχ hn' hd'
  exact frame_negative (smooth_modulus hy) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))
    hχ hn' hd'

end PoleLimits

end ANNS.ChapterIII.UedaLevi
