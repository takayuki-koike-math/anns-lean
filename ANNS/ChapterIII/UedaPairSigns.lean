module

public import ANNS.ChapterIII.UedaLeadingDeterminant

/-! # ANNS V.4.6. An explicit negative vector and positivity in a moving two-frame -/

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
variable {a b c θ H : ℂ} {t ε : ℝ}

def pairValue (a b c r q : ℂ) : ℂ :=
  r * (conj r * a + conj q * b) + q * (conj r * conj b + conj q * c)

theorem complete_square (ha : conj a = a) (b c r q : ℂ) :
    a.re * (pairValue a b c r q).re =
      ‖a*r + conj b*q‖^2 + minor a b c * ‖q‖^2 := by
  let y := a*r + conj b*q
  have h : a * pairValue a b c r q =
      y * conj y + (a*c - b * conj b) * (q * conj q) := by
    simp only [pairValue,y,map_add,map_mul,starRingEnd_self_apply,ha]
    ring
  rw [Complex.mul_conj y,Complex.mul_conj q,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
  have he := congrArg Complex.re h
  rw [Complex.add_re,Complex.ofReal_re,mul_comm _ ((‖q‖^2 : ℝ) : ℂ),
    Complex.re_ofReal_mul,mul_comm (‖q‖^2)] at he
  rw [← Complex.re_ofReal_mul,Complex.conj_eq_iff_re.mp ha]
  exact he

theorem pair_positive (ha : conj a = a) (hp : 0 < a.re) (hm : 0 < minor a b c)
    (r q : ℂ) (hne : r ≠ 0 ∨ q ≠ 0) : 0 < (pairValue a b c r q).re := by
  apply (mul_pos_iff_of_pos_left hp).mp
  rw [complete_square ha]
  by_cases h : q = 0
  · have hr : r ≠ 0 := hne.resolve_right (not_not.mpr h)
    have hn : a ≠ 0 := fun e => (ne_of_gt hp) (by rw [e,Complex.zero_re])
    rw [h,mul_zero,add_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    exact sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hn hr))
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr h)))

theorem pair_negative (ha : conj a = a) (hp : 0 < a.re) (hm : minor a b c < 0) :
    (pairValue a b c (-(conj b)) a).re < 0 := by
  have hn : a ≠ 0 := fun e => (ne_of_gt hp) (by rw [e,Complex.zero_re])
  have e := complete_square ha b c (-conj b) a
  rw [show a * -conj b + conj b * a = 0 by ring,norm_zero,
    zero_pow (by decide : 2 ≠ 0),zero_add] at e
  have h : a.re * (pairValue a b c (-conj b) a).re < 0 := e.trans_lt
    (mul_neg_of_neg_of_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hn)))
  exact lt_of_not_ge fun u => h.not_ge (mul_nonneg hp.le u)

end ANNS.ChapterIII.UedaLevi
