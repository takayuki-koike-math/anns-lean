module

public import ANNS.ChapterIII.UedaPlaneModel

/-! # ANNS V.4.6. One positive coefficient for both sides of the critical exponent -/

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

variable {s : ℂ × ℂ → ℝ} {δ : ℝ}

/-- A single choice of δ works for every t away from 1/2. -/
def density (g : ℂ × ℂ → ℂ) (χ : ℂ × ℂ → ℝ) (p : ℂ × ℂ) (δ : ℝ) : ℝ :=
  ‖D (co g) p T‖^2 + δ * (levi (rc χ) p T T).re

theorem density_eq (g : ℂ × ℂ → ℂ) (χ : ℂ × ℂ → ℝ) (p : ℂ × ℂ) (t δ : ℝ) :
    balance (D (co g) p T) χ p T t ((2*t-1)*δ) = (2*t-1) * density g χ p δ := by
  unfold density balance
  ring

theorem modulus_tangent (p : ℂ × ℂ) :
    levi (rc (fun z : ℂ × ℂ => ‖z.1‖ ^ 2)) p T T = 1 := by
  have h : levi Prod.fst p T T = 0 :=
    levi_zero_Db (Eventually.of_forall fun _ => Db_holomorphic differentiableAt_fst T) T
  have e : D Prod.fst p T = 1 := by
    rw [D_holomorphic differentiableAt_fst,fderiv_fst]
    rfl
  have b : D (co Prod.fst) p T = 0 := by
    unfold co
    rw [D_conj differentiableAt_fst,Db_holomorphic differentiableAt_fst,map_zero]
  change levi (rc (modulus Prod.fst)) p T T = 1
  rw [levi_modulus contDiffAt_fst,h,e,b]
  simp

theorem cut_tangent (he : χ =ᶠ[𝓝 p] (fun z => ‖z.1‖ ^ 2)) :
    (levi (rc χ) p T T).re = 1 := by
  have h : rc χ =ᶠ[𝓝 p] rc (fun z => ‖z.1‖ ^ 2) :=
    he.mono fun _ hz => congrArg Complex.ofReal hz
  rw [levi_congr h,modulus_tangent,Complex.one_re]

namespace Model

theorem positive (h : Model m p g s χ) (hm : 0 < m)
    (hd : 0 < density g χ p δ) (ht : 1 < 2*t) :
    ∀ᶠ y in puncture p, positiveAt (perturbed s χ t ((2*t-1)*δ)) y := by
  have hb : 0 < balance (D (co g) p T) χ p T t ((2*t-1)*δ) := by
    rw [density_eq]
    exact mul_pos (sub_pos.mpr ht) hd
  have he := (h.limits hm).positive (h.cut.self_of_nhds.of_le (by simp)) (by linarith) hb
  filter_upwards [he,h.entries t ((2*t-1)*δ)] with y hy ey u hu
  rw [ey]
  exact hy u hu

theorem negative (h : Model m p g s χ) (hm : 0 < m)
    (hd : 0 < density g χ p δ) (ht : 0 < t) (hl : 2*t < 1) :
    ∀ᶠ y in puncture p, negativeAt (perturbed s χ t ((2*t-1)*δ)) y := by
  have hb : balance (D (co g) p T) χ p T t ((2*t-1)*δ) < 0 := by
    rw [density_eq]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hl) hd
  have he := (h.limits hm).negative (h.cut.self_of_nhds.of_le (by simp)) ht hb
  filter_upwards [he,h.entries t ((2*t-1)*δ)] with y hy ey
  obtain ⟨u,hu⟩ := hy
  exact ⟨u,by rw [ey]; exact hu⟩

end Model

end Plane

end ANNS.ChapterIII.UedaLevi
