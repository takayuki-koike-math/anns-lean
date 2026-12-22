module

public import ANNS.ChapterIII.UedaPoleDerivatives

/-! # ANNS V.4.6. Reduction of all four second derivatives to the tangential remainder -/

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

theorem reduce (m : ℕ) (hy : y.2 ≠ 0) (hg : ContDiffAt ℝ 2 g y) (u v : ℂ × ℂ) :
    levi (pole m g) y u v = levi g y u v := by
  unfold pole
  rw [levi_add (regular m hy) hg,main_levi m hy,zero_add]

theorem row (m : ℕ) (hp : p.2 = 0) (hg : ContDiffAt ℝ 2 g p)
    {v : ℂ × ℂ → ℂ × ℂ} {a : ℂ × ℂ} (hv : Tendsto v (puncture p) (𝓝 a)) :
    Tendsto (fun y => levi (pole m g) y (N m y) (v y) * conj (pole m g y))
      (puncture p) (𝓝 0) := by
  have h := (levi_limit hg (near p) (tendsto_const_nhds (x := V)) hv).mul
    (conj_right (scaled m hp hg.continuousAt))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [off p,(c2_near hg).filter_mono (near p)] with y hy h
  rw [reduce m hy h,N,levi_left,mul_assoc,mul_left_comm]

theorem col (m : ℕ) (hp : p.2 = 0) (hg : ContDiffAt ℝ 2 g p) :
    Tendsto (fun y => levi (pole m g) y T (N m y) * conj (pole m g y))
      (puncture p) (𝓝 0) := by
  have h := (levi_limit hg (near p) (tendsto_const_nhds (x := T))
    (tendsto_const_nhds (x := V))).mul (scaled_conj m hp hg.continuousAt)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [off p,(c2_near hg).filter_mono (near p)] with y hy h
  rw [reduce m hy h,N,levi_right h,mul_assoc,mul_left_comm]

/-- Vanishing to normal order k, tested by multiplication. This form
is stable under conjugation without a choice of argument of w. -/
def TangentOrder (p : ℂ × ℂ) (k : ℕ) (f : ℂ × ℂ → ℂ) : Prop :=
  ∀ F : ℂ × ℂ → ℂ, Tendsto (fun y => y.2 ^ k * F y) (puncture p) (𝓝 0) →
    Tendsto (fun y => levi f y T T * F y) (puncture p) (𝓝 0)

theorem limits (hm : 0 < m) (hp : p.2 = 0) (hg : ContDiffAt ℝ 2 g p)
    (he : TangentOrder p (m+1) g) :
    PoleLimits (puncture p) p (pole m g) (N m) T (D g p T) (D (co g) p T) := by
  refine ⟨near p,smooth m hg,pole_ne hm hp hg.continuousAt,inverse hm hp hg.continuousAt,
    normal m hp,(off p).mono fun _ hy => span hm hy,dn hm hp hg,bn m hp hg,dt m hg,bt m hg,
    row m hp hg (normal m hp),row m hp hg tendsto_const_nhds,col m hp hg,?_⟩
  apply (he (co (pole m g)) (conj_right (cancel m hp hg.continuousAt))).congr'
  filter_upwards [off p,(c2_near hg).filter_mono (near p)] with y hy h
  rw [reduce m hy h]
  rfl

end Plane

end ANNS.ChapterIII.UedaLevi
