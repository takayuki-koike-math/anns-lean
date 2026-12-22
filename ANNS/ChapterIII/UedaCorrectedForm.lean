module

public import ANNS.ChapterIII.UedaPowerForm

/-! # ANNS V.4.6. Second derivatives of the corrected potential -/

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

def relativeD (s : E → ℝ) (x u : E) : ℂ := D (rc s) x u / rc s x

/-- The full normalized matrix entry. The normalizing factor is a positive
real number, independent of the two directions. -/
def entry (s χ : E → ℝ) (t ε : ℝ) (x u v : E) : ℂ :=
  (t:ℂ) * primary s t x u v + (ε:ℂ) * (levi (rc χ) x u v +
    ((t:ℂ) - 1) * (Db (rc χ) x v * relativeD s x u +
      D (rc χ) x u * conj (relativeD s x v) +
      rc χ x * primary s (t-1) x u v * (rc s x)⁻¹))

theorem conjugate_relative (h : DifferentiableAt ℝ s x) (v : E) :
    conj (relativeD s x v) = Db (rc s) x v / rc s x := by
  rw [relativeD,map_div₀,db_rc h]
  exact congrArg (fun a => conj (D (rc s) x v) / a) (Complex.conj_ofReal (s x))

theorem levi_perturbed (hs : ContDiffAt ℝ 2 s x) (hx : s x ≠ 0)
    (hc : ContDiffAt ℝ 2 χ x) (t ε : ℝ) (u v : E) :
    levi (rc (perturbed s χ t ε)) x u v =
      pw s (t-1) x * entry s χ t ε x u v := by
  have hχ := rc_smooth hc
  have hp : ContDiffAt ℝ 2 (fun y => rc χ y * pw s (t-1) y) x :=
    hχ.mul (pw_smooth hs hx (t-1))
  have hq : ContDiffAt ℝ 2 (fun y => (ε:ℂ) * (rc χ y * pw s (t-1) y)) x :=
    contDiffAt_const.mul hp
  have hd := hs.differentiableAt (by norm_num)
  rw [rc_perturbed,levi_add (pw_smooth hs hx t) hq,levi_scale _ hp,
    levi_mul hχ (pw_smooth hs hx (t-1)),levi_pw hs hx,levi_pw hs hx,
    d_power hd hx,db_power hd hx,pw_sub s x (t-1) hx,Complex.ofReal_sub,Complex.ofReal_one,
    entry,conjugate_relative hd]
  unfold relativeD
  ring

theorem sign_entry (hs : ContDiffAt ℝ 2 s x) (hx : 0 < s x)
    (hc : ContDiffAt ℝ 2 χ x) (t ε : ℝ) (u : E) :
    (0 < (levi (rc (perturbed s χ t ε)) x u u).re ↔ 0 < (entry s χ t ε x u u).re) ∧
    ((levi (rc (perturbed s χ t ε)) x u u).re < 0 ↔ (entry s χ t ε x u u).re < 0) := by
  rw [levi_perturbed hs hx.ne' hc,pw,Complex.re_ofReal_mul]
  have h := Real.rpow_pos_of_pos hx (t-1)
  refine ⟨mul_pos_iff_of_pos_left h,?_,mul_neg_of_pos_of_neg h⟩
  exact fun e => lt_of_not_ge fun u => e.not_ge (mul_nonneg h.le u)

end ANNS.ChapterIII.UedaLevi
