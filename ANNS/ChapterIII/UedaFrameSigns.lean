module

public import ANNS.ChapterIII.UedaPairSigns

/-! # ANNS V.4.6. Determinant tests for the full corrected Levi form -/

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

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem pw_ne (h : 0 < s x) (t : ℝ) : pw s t x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos h t).ne'

theorem entry_swap (hs : ContDiffAt ℝ 2 s x) (hx : 0 < s x)
    (hc : ContDiffAt ℝ 2 χ x) (t ε : ℝ) (u v : E) :
    entry s χ t ε x u v = conj (entry s χ t ε x v u) := by
  apply mul_left_cancel₀ (pw_ne hx (t-1))
  have h := real_pair (perturbed_smooth hs hx.ne' hc t ε) u v
  rw [levi_perturbed hs hx.ne' hc,levi_perturbed hs hx.ne' hc,map_mul,
    show conj (pw s (t-1) x) = pw s (t-1) x from Complex.conj_ofReal _] at h
  exact h

theorem entry_pair (hs : ContDiffAt ℝ 2 s x) (hx : 0 < s x)
    (hc : ContDiffAt ℝ 2 χ x) (t ε : ℝ) (u v : E) (r q : ℂ) :
    entry s χ t ε x (r • u + q • v) (r • u + q • v) =
      pairValue (entry s χ t ε x u u) (entry s χ t ε x u v) (entry s χ t ε x v v) r q := by
  apply mul_left_cancel₀ (pw_ne hx (t-1))
  have h := rc_smooth (perturbed_smooth hs hx.ne' hc t ε)
  rw [← levi_perturbed hs hx.ne' hc,levi_add_left,levi_left,levi_left,
    levi_add_right h,levi_add_right h,levi_right h,levi_right h,levi_right h,levi_right h,
    levi_perturbed hs hx.ne' hc,levi_perturbed hs hx.ne' hc,levi_perturbed hs hx.ne' hc,
    levi_perturbed hs hx.ne' hc,entry_swap hs hx hc t ε v u,pairValue]
  ring

def positiveAt (s : E → ℝ) (x : E) : Prop :=
  ∀ u : E, u ≠ 0 → 0 < (levi (rc s) x u u).re

def negativeAt (s : E → ℝ) (x : E) : Prop :=
  ∃ u : E, (levi (rc s) x u u).re < 0

def determinant (s χ : E → ℝ) (t ε : ℝ) (x u v : E) :=
  minor (entry s χ t ε x u u) (entry s χ t ε x u v) (entry s χ t ε x v v)

theorem frame_positive (hs : ContDiffAt ℝ 2 s x) (hx : 0 < s x)
    (hc : ContDiffAt ℝ 2 χ x) {u v : E} (hspan : ∀ w : E, ∃ r q : ℂ, w = r • u + q • v)
    (hn : 0 < (entry s χ t ε x u u).re) (hd : 0 < determinant s χ t ε x u v) :
    positiveAt (perturbed s χ t ε) x := by
  intro w hw
  obtain ⟨r,q,rfl⟩ := hspan w
  apply (sign_entry hs hx hc t ε _).1.mpr
  rw [entry_pair hs hx hc]
  apply pair_positive (entry_swap hs hx hc t ε u u).symm hn hd
  by_contra! e
  exact hw (by rw [e.1,e.2,zero_smul,zero_smul,add_zero])

theorem frame_negative (hs : ContDiffAt ℝ 2 s x) (hx : 0 < s x)
    (hc : ContDiffAt ℝ 2 χ x) {u v : E}
    (hn : 0 < (entry s χ t ε x u u).re) (hd : determinant s χ t ε x u v < 0) :
    negativeAt (perturbed s χ t ε) x := by
  refine ⟨(-conj (entry s χ t ε x u v)) • u + entry s χ t ε x u u • v,?_⟩
  apply (sign_entry hs hx hc t ε _).2.mpr
  rw [entry_pair hs hx hc]
  exact pair_negative (entry_swap hs hx hc t ε u u).symm hn hd

end ANNS.ChapterIII.UedaLevi
