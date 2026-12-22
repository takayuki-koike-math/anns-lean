module

public import ANNS.ChapterIII.UedaPrincipalForm

/-! # ANNS V.4.6. Phase independence of the leading determinant -/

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

def minor (a b c : ℂ) : ℝ := (a * c - b * conj b).re

def leadingNormal (t : ℝ) (θ : ℂ) :=
  (t:ℂ) * principalForm t θ (-1) 0 (-1) 0

def leadingCross (t : ℝ) (θ a b : ℂ) :=
  (t:ℂ) * principalForm t θ (-1) 0 a b

def leadingTangent (t ε : ℝ) (θ a b H : ℂ) :=
  (t:ℂ) * principalForm t θ a b a b + (ε:ℂ)*H

theorem normal_value (t : ℝ) (θ : ℂ) : leadingNormal t θ = (t:ℂ)^2 := by
  simp only [leadingNormal,principalForm,map_neg,map_zero,map_one]
  ring

theorem normal_pos (ht : 0 < t) (θ : ℂ) : 0 < (leadingNormal t θ).re := by
  rw [normal_value,← Complex.ofReal_pow,Complex.ofReal_re]
  exact sq_pos_of_pos ht

theorem leading_det (hθ : ‖θ‖ = 1) (t ε : ℝ) (a b H : ℂ) :
    leadingNormal t θ * leadingTangent t ε θ a b H -
      leadingCross t θ a b * conj (leadingCross t θ a b) =
    (t:ℂ)^2 * ((2*(t:ℂ)-1) * (b*conj b) + (ε:ℂ)*H) := by
  have hz : θ * conj θ = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hθ,one_pow,Complex.ofReal_one]
  rw [normal_value]
  simp only [leadingCross,leadingTangent,principalForm,map_neg,map_one,map_zero,map_mul,
    map_add,map_sub,Complex.conj_ofReal,starRingEnd_self_apply]
  linear_combination -((t:ℂ)^2*((t:ℂ)-1)^2*b*conj b) * hz

theorem minor_formula (hθ : ‖θ‖ = 1) (t ε : ℝ) (a b H : ℂ) :
    minor (leadingNormal t θ) (leadingCross t θ a b) (leadingTangent t ε θ a b H) =
      t^2 * ((2*t-1)*‖b‖^2 + ε*H.re) := by
  rw [minor,leading_det hθ,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.add_re,Complex.re_ofReal_mul]
  rw [show 2*(t:ℂ)-1 = ((2*t-1:ℝ):ℂ) by push_cast; ring,Complex.re_ofReal_mul,
    Complex.ofReal_re]

theorem minor_limit {ι : Type} {l : Filter ι} {u v w : ι → ℂ} (t ε : ℝ)
    (hθ : ‖θ‖ = 1)
    (hn : Tendsto u l (𝓝 (leadingNormal t θ)))
    (hc : Tendsto v l (𝓝 (leadingCross t θ a b)))
    (ht : Tendsto w l (𝓝 (leadingTangent t ε θ a b H))) :
    Tendsto (fun i => minor (u i) (v i) (w i)) l
      (𝓝 (t^2 * ((2*t-1)*‖b‖^2 + ε*H.re))) := by
  rw [← minor_formula hθ t ε a b H]
  exact (Complex.continuous_re.tendsto _).comp
    ((hn.mul ht).sub (hc.mul ((Complex.continuous_conj.tendsto _).comp hc)))

end ANNS.ChapterIII.UedaLevi
