module

public import ANNS.ChapterIII.UedaLeviProducts
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # ANNS V.4.6. First derivatives of a positive real function to a real power -/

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

def rc (s : E → ℝ) (x : E) : ℂ := s x
def pw (s : E → ℝ) (t : ℝ) (x : E) : ℂ := ((s x ^ t : ℝ) : ℂ)

theorem rc_smooth {k : WithTop ℕ∞} (h : ContDiffAt ℝ k s x) :
    ContDiffAt ℝ k (rc s) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x h

theorem rc_diff (h : DifferentiableAt ℝ s x) :
    DifferentiableAt ℝ (rc s) x :=
  Complex.ofRealCLM.differentiableAt.comp x h

theorem rc_fderiv (h : DifferentiableAt ℝ s x) (u : E) :
    fderiv ℝ (rc s) x u = (fderiv ℝ s x u : ℂ) := by
  have e : HasFDerivAt (rc s) (Complex.ofRealCLM.comp (fderiv ℝ s x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h.hasFDerivAt
  rw [e.fderiv]
  rfl

theorem pw_smooth {k : WithTop ℕ∞} (h : ContDiffAt ℝ k s x)
    (hx : s x ≠ 0) (t : ℝ) :
    ContDiffAt ℝ k (pw s t) x :=
  rc_smooth (h.rpow (contDiffAt_const (c := t)) hx)

theorem pw_diff (h : DifferentiableAt ℝ s x) (hx : s x ≠ 0) (t : ℝ) :
    DifferentiableAt ℝ (pw s t) x :=
  rc_diff (h.rpow_const (Or.inl hx))

theorem pw_fderiv (h : DifferentiableAt ℝ s x) (hx : s x ≠ 0) (t : ℝ) (u : E) :
    fderiv ℝ (pw s t) x u = (t:ℂ) * pw s (t-1) x * fderiv ℝ (rc s) x u := by
  have e := h.hasFDerivAt.rpow_const (p := t) (Or.inl hx)
  change fderiv ℝ (rc (fun y => s y ^ t)) x u = _
  rw [rc_fderiv e.differentiableAt,e.fderiv,smul_apply,smul_eq_mul,
    rc_fderiv h,Complex.ofReal_mul,Complex.ofReal_mul]
  rfl

theorem d_power (h : DifferentiableAt ℝ s x) (hx : s x ≠ 0) (t : ℝ) (u : E) :
    D (pw s t) x u = (t:ℂ) * pw s (t-1) x * D (rc s) x u := by
  simp only [D,pw_fderiv h hx]
  ring

theorem db_power (h : DifferentiableAt ℝ s x) (hx : s x ≠ 0) (t : ℝ) (u : E) :
    Db (pw s t) x u = (t:ℂ) * pw s (t-1) x * Db (rc s) x u := by
  simp only [Db,pw_fderiv h hx]
  ring

theorem db_rc (h : DifferentiableAt ℝ s x) (v : E) :
    Db (rc s) x v = conj (D (rc s) x v) := by
  have e := Db_conj (rc_diff h) v
  simp only [rc,Complex.conj_ofReal] at e
  exact e

theorem real_pair (h : ContDiffAt ℝ 2 s x) (u v : E) :
    levi (rc s) x u v = conj (levi (rc s) x v u) :=
  levi_real (rc_smooth h) (Eventually.of_forall fun _ => Complex.conj_ofReal _) u v

end ANNS.ChapterIII.UedaLevi
