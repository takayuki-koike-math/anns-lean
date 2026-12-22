module

public import ANNS.ChapterIII.UedaSignCriterion

/-! # ANNS V.4.6. Normal scaling and the principal part in adapted coordinates -/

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

def T : ℂ × ℂ := (1,0)
def V : ℂ × ℂ := (0,1)
def scale (m : ℕ) (y : ℂ × ℂ) := y.2 ^ (m+1) / (m:ℂ)
def N (m : ℕ) (y : ℂ × ℂ) := scale m y • V
def puncture (p : ℂ × ℂ) : Filter (ℂ × ℂ) := 𝓝[{y | y.2 ≠ 0}] p
def main (m : ℕ) (y : ℂ × ℂ) := (y.2 ^ m)⁻¹
def pole (m : ℕ) (g : ℂ × ℂ → ℂ) (y : ℂ × ℂ) := main m y + g y

theorem near (p : ℂ × ℂ) : puncture p ≤ 𝓝 p := nhdsWithin_le_nhds

theorem off (p : ℂ × ℂ) : ∀ᶠ y in puncture p, y.2 ≠ 0 := self_mem_nhdsWithin

theorem scale_ne (hm : 0 < m) (hy : y.2 ≠ 0) : scale m y ≠ 0 :=
  div_ne_zero (pow_ne_zero _ hy) (Nat.cast_ne_zero.mpr hm.ne')

theorem span (hm : 0 < m) (hy : y.2 ≠ 0) (w : ℂ × ℂ) :
    ∃ r q : ℂ, w = r • N m y + q • T := by
  refine ⟨w.2 / scale m y, w.1, ?_⟩
  rw [N,smul_smul,div_mul_cancel₀ _ (scale_ne hm hy)]
  ext <;> simp [V,T]

theorem scale_limit (m : ℕ) (hp : p.2 = 0) :
    Tendsto (scale m) (puncture p) (𝓝 0) := by
  have h : Continuous (scale m) := (continuous_snd.pow _).div_const _
  simpa only [scale,hp,zero_pow (Nat.succ_ne_zero _),zero_div] using
    (h.tendsto p).mono_left (near p)

theorem normal (m : ℕ) (hp : p.2 = 0) :
    Tendsto (N m) (puncture p) (𝓝 0) := by
  unfold N
  simpa only [zero_smul] using (scale_limit m hp).smul
    (tendsto_const_nhds (x := V))

theorem main_smooth (m : ℕ) (hy : y.2 ≠ 0) : ContDiffAt ℂ ∞ (main m) y :=
  (contDiffAt_snd.pow m).inv (pow_ne_zero _ hy)

theorem main_derivative (m : ℕ) (hy : y.2 ≠ 0) (u : ℂ × ℂ) :
    D (main m) y u = (-(m : ℂ) * y.2 ^ (m-1) / (y.2^m)^2) * u.2 := by
  have h := ((hasDerivAt_pow m y.2).inv (pow_ne_zero m hy)).comp_hasFDerivAt y
    (hasFDerivAt_snd (𝕜 := ℂ))
  change HasFDerivAt (main m) _ y at h
  rw [D_holomorphic h.differentiableAt,h.fderiv]
  simp [neg_mul]

theorem main_normal (hm : 0 < m) (hy : y.2 ≠ 0) :
    D (main m) y (N m y) = -1 := by
  rw [main_derivative m hy, N, Prod.smul_snd, smul_eq_mul]
  have e : y.2 ^ (m-1) * y.2 = y.2^m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  simp only [V,scale,mul_one,pow_succ]
  have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp
  linear_combination -e

theorem main_tangent (m : ℕ) (hy : y.2 ≠ 0) : D (main m) y T = 0 := by
  rw [main_derivative m hy]
  exact mul_zero _

theorem main_levi (m : ℕ) (hy : y.2 ≠ 0) (u v : ℂ × ℂ) : levi (main m) y u v = 0 := by
  apply levi_zero_Db _ u
  filter_upwards [continuous_snd.continuousAt.eventually_ne hy] with z hz
  exact Db_holomorphic ((main_smooth m hz).differentiableAt (by simp)) _

end Plane

end ANNS.ChapterIII.UedaLevi
