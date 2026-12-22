module

public import ANNS.ChapterIII.UedaPoleCancellation

/-! # ANNS V.4.6. First derivatives in the scaled frame -/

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

theorem regular (m : ℕ) (hy : y.2 ≠ 0) : ContDiffAt ℝ 2 (main m) y :=
  ((main_smooth m hy).restrict_scalars ℝ).of_le (by simp)

theorem smooth (m : ℕ) (hg : ContDiffAt ℝ 2 g p) :
    ∀ᶠ y in puncture p, ContDiffAt ℝ 2 (pole m g) y := by
  filter_upwards [off p,(c2_near hg).filter_mono (near p)] with y hy h
  exact (regular m hy).add h

theorem d_pole (m : ℕ) (hy : y.2 ≠ 0) (hg : ContDiffAt ℝ 2 g y) (u : ℂ × ℂ) :
    D (pole m g) y u = D (main m) y u + D g y u :=
  d_add (dx (regular m hy)) (dx hg) u

theorem d_co (m : ℕ) (hy : y.2 ≠ 0) (hg : ContDiffAt ℝ 2 g y) (u : ℂ × ℂ) :
    D (co (pole m g)) y u = D (co g) y u := by
  have hm := dx (regular m hy)
  unfold co pole
  rw [D_conj (show DifferentiableAt ℝ (fun z => main m z + g z) y from hm.add (dx hg)),db_add hm (dx hg),
    Db_holomorphic ((main_smooth m hy).differentiableAt (by simp)),zero_add,D_conj (dx hg)]

theorem dn (hm : 0 < m) (hp : p.2 = 0) (hg : ContDiffAt ℝ 2 g p) :
    Tendsto (fun y => D (pole m g) y (N m y)) (puncture p) (𝓝 (-1)) := by
  have h : Tendsto (fun y => D g y (N m y)) (puncture p) (𝓝 0) := by
    simpa [D] using d_limit hg (near p) (normal m hp)
  have e := h.const_add (-1)
  rw [add_zero] at e
  apply e.congr'
  filter_upwards [off p,(c2_near hg).filter_mono (near p)] with y hy h
  rw [d_pole m hy h,main_normal hm hy]

theorem bn (m : ℕ) (hp : p.2 = 0) (hg : ContDiffAt ℝ 2 g p) :
    Tendsto (fun y => D (co (pole m g)) y (N m y)) (puncture p) (𝓝 0) := by
  have h : Tendsto (fun y => D (co g) y (N m y)) (puncture p) (𝓝 0) := by
    simpa [D] using d_limit (smooth_co hg) (near p) (normal m hp)
  apply h.congr'
  filter_upwards [off p,(c2_near hg).filter_mono (near p)] with y hy h
  rw [d_co m hy h]

theorem dt (m : ℕ) (hg : ContDiffAt ℝ 2 g p) :
    Tendsto (fun y => D (pole m g) y T) (puncture p) (𝓝 (D g p T)) := by
  apply (d_limit hg (near p) (tendsto_const_nhds (x := T))).congr'
  filter_upwards [off p,(c2_near hg).filter_mono (near p)] with y hy h
  rw [d_pole m hy h,main_tangent m hy,zero_add]

theorem bt (m : ℕ) (hg : ContDiffAt ℝ 2 g p) :
    Tendsto (fun y => D (co (pole m g)) y T) (puncture p) (𝓝 (D (co g) p T)) := by
  apply (d_limit (smooth_co hg) (near p) (tendsto_const_nhds (x := T))).congr'
  filter_upwards [off p,(c2_near hg).filter_mono (near p)] with y hy h
  rw [d_co m hy h]

end Plane

end ANNS.ChapterIII.UedaLevi
