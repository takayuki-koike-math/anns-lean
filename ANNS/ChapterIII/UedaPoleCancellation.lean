module

public import ANNS.ChapterIII.UedaNormalFrame

/-! # ANNS V.4.6. Cancellation of one more normal factor than the pole order -/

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

def numerator (m : ℕ) (g : ℂ × ℂ → ℂ) (y : ℂ × ℂ) := 1 + y.2^m * g y

theorem clear (m : ℕ) (g : ℂ × ℂ → ℂ) (hy : y.2 ≠ 0) :
    y.2^m * pole m g y = numerator m g y := by
  rw [pole,main,mul_add,mul_inv_cancel₀ (pow_ne_zero m hy)]
  rfl

theorem center (hm : 0 < m) (hp : p.2 = 0) (g : ℂ × ℂ → ℂ) :
    numerator m g p = 1 := by simp [numerator,hp,zero_pow hm.ne']

theorem num_smooth {r : WithTop ℕ∞} (m : ℕ) (hg : ContDiffAt ℝ r g p) :
    ContDiffAt ℝ r (numerator m g) p := contDiffAt_const.add ((contDiffAt_snd.pow _).mul hg)

theorem num_cont (m : ℕ) (hg : ContinuousAt g p) :
    ContinuousAt (numerator m g) p :=
  continuousAt_const.add ((continuousAt_snd.pow _).mul hg)

theorem pole_ne (hm : 0 < m) (hp : p.2 = 0) (hg : ContinuousAt g p) :
    ∀ᶠ y in puncture p, pole m g y ≠ 0 := by
  have e : numerator m g p ≠ 0 := by rw [center hm hp]; exact one_ne_zero
  filter_upwards [off p,((num_cont m hg).eventually_ne e).filter_mono (near p)] with y hy he
  intro h
  exact he (by rw [← clear m g hy,h,mul_zero])

theorem inverse (hm : 0 < m) (hp : p.2 = 0) (hg : ContinuousAt g p) :
    Tendsto (fun y => (pole m g y)⁻¹) (puncture p) (𝓝 0) := by
  have h : ContinuousAt (fun y => y.2^m / numerator m g y) p :=
    (continuousAt_snd.pow m).div (num_cont m hg) (by rw [center hm hp]; exact one_ne_zero)
  have e : p.2^m / numerator m g p = 0 := by rw [hp,zero_pow hm.ne',zero_div]
  rw [← e]
  apply (h.tendsto.mono_left (near p)).congr'
  filter_upwards [off p] with y hy
  rw [← clear m g hy,div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero m hy),one_mul]

theorem cancel (m : ℕ) (hp : p.2 = 0) (hg : ContinuousAt g p) :
    Tendsto (fun y => y.2^(m+1) * pole m g y) (puncture p) (𝓝 0) := by
  have h : ContinuousAt (fun y => y.2 * numerator m g y) p :=
    continuousAt_snd.mul (num_cont m hg)
  have e : p.2 * numerator m g p = 0 := by rw [hp,zero_mul]
  rw [← e]
  apply (h.tendsto.mono_left (near p)).congr'
  filter_upwards [off p] with y hy
  rw [← clear m g hy,← mul_assoc,pow_succ']

theorem conj_right {ι : Type} {l : Filter ι} {a b : ι → ℂ}
    (h : Tendsto (fun y => a y * b y) l (𝓝 0)) :
    Tendsto (fun y => a y * conj (b y)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  simpa only [norm_mul,Complex.norm_conj] using h

theorem scaled (m : ℕ) (hp : p.2 = 0) (hg : ContinuousAt g p) :
    Tendsto (fun y => scale m y * pole m g y) (puncture p) (𝓝 0) := by
  simpa only [scale,div_mul_eq_mul_div,zero_div] using (cancel m hp hg).div_const (m:ℂ)

theorem scaled_conj (m : ℕ) (hp : p.2 = 0) (hg : ContinuousAt g p) :
    Tendsto (fun y => conj (scale m y) * conj (pole m g y)) (puncture p) (𝓝 0) := by
  simpa only [Function.comp_def,map_mul,map_zero] using
    (Complex.continuous_conj.tendsto _).comp (scaled m hp hg)

end Plane

end ANNS.ChapterIII.UedaLevi
