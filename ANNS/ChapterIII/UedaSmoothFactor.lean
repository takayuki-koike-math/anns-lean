module

public import ANNS.ChapterIII.UedaPoleCancellation

/-! # ANNS V.4.6. A smooth transverse factor for arbitrary exponents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2170000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open Filter Set Wirtinger Levi
open scoped Topology ContDiff ComplexConjugate
variable {m k : ℕ} {p y : ℂ × ℂ} {f g : ℂ × ℂ → ℂ} {χ : ℂ × ℂ → ℝ} {t ε : ℝ}

namespace Plane

def weight (m : ℕ) (y : ℂ × ℂ) : ℝ := ‖y.2^m‖^2

def factor (m : ℕ) (g : ℂ × ℂ → ℂ) (χ : ℂ × ℂ → ℝ) (t ε : ℝ) (y : ℂ × ℂ) : ℝ :=
  let c := modulus (numerator m g) y
  (c + ε * χ y * weight m y) * c^(t-1)

theorem factor_one (hm : 0 < m) (hp : p.2 = 0) (g : ℂ × ℂ → ℂ)
    (χ : ℂ × ℂ → ℝ) (t ε : ℝ) : factor m g χ t ε p = 1 := by
  simp [factor,modulus,center hm hp g,weight,hp,zero_pow hm.ne']

theorem weight_smooth {r : WithTop ℕ∞} (m : ℕ) : ContDiffAt ℝ r (weight m) y :=
  smooth_modulus (contDiffAt_snd.pow m)

theorem factor_smooth {r : WithTop ℕ∞} (m : ℕ) (hg : ContDiffAt ℝ r g y)
    (hc : ContDiffAt ℝ r χ y) (hn : numerator m g y ≠ 0) (t ε : ℝ) :
    ContDiffAt ℝ r (factor m g χ t ε) y := by
  have hd := smooth_modulus (num_smooth m hg)
  have h : modulus (numerator m g) y ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hn)
  exact (hd.add ((contDiffAt_const.mul hc).mul (weight_smooth m))).mul
    (hd.rpow contDiffAt_const h)

theorem weight_power (m : ℕ) (y : ℂ × ℂ) (t : ℝ) :
    (weight m y ^ t)⁻¹ = ‖y.2‖ ^ (-(2*(m:ℝ)*t)) := by
  rw [Real.rpow_neg (norm_nonneg _),Real.rpow_mul (norm_nonneg _),mul_comm (2:ℝ),
    Real.rpow_natCast_mul (norm_nonneg _)]
  simp [weight,norm_pow]

theorem divide {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (a t ε : ℝ) :
    (c/d)^t + ε * (a * (c/d)^(t-1)) = (d^t)⁻¹ * ((c + ε*a*d) * c^(t-1)) := by
  rw [Real.rpow_sub_one (div_pos hc hd).ne',Real.rpow_sub_one hc.ne',
    Real.div_rpow hc.le hd.le]
  have h : d ^ t ≠ 0 := (Real.rpow_pos_of_pos hd t).ne'
  field_simp

theorem factor_formula (m : ℕ) (hy : y.2 ≠ 0) (hn : numerator m g y ≠ 0)
    (χ : ℂ × ℂ → ℝ) (t ε : ℝ) :
    perturbed (modulus (pole m g)) χ t ε y = ‖y.2‖ ^ (-(2*(m:ℝ)*t)) * factor m g χ t ε y := by
  have hd : 0 < weight m y := sq_pos_of_pos (norm_pos_iff.mpr (pow_ne_zero _ hy))
  have hc : 0 < modulus (numerator m g) y := sq_pos_of_pos (norm_pos_iff.mpr hn)
  have h : modulus (pole m g) y = modulus (numerator m g) y / weight m y := by
    rw [eq_div_iff hd.ne',modulus,modulus,← clear m g hy,norm_mul,mul_pow,mul_comm,weight]
  rw [perturbed,h,divide hc hd,weight_power]
  rfl

end Plane

end ANNS.ChapterIII.UedaLevi
