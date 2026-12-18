module

public import ANNS.ChapterIII.StrictHessian
public import ANNS.ChapterI.HessianConvexity

/-! # ANNS III.2.85. Real expressions for the diagonal and the chain rule with an arbitrary real intermediate space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Chain

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic
open scoped ComplexOrder ComplexConjugate Matrix

variable {m n : ℕ} {U V : Set (H n)} {W : Set (H m)} {x y v : H n}
  {f g : H n → ℝ} {u w : H n → WithBot ℝ} {s t r ε : ℝ}

open Strict ANNS

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {F : H n → E} {χ : E → ℝ}

def quad (F : H n → E) (x v : H n) : E :=
  (4:ℝ)⁻¹ • (sndD F x v v + sndD F x (Complex.I • v) (Complex.I • v))

theorem quad_real (f : H n → ℝ) (x v : H n) :
    quad f x v = (sndD f x v v + sndD f x (Complex.I • v) (Complex.I • v)) / 4 := by
  rw [quad,smul_eq_mul,div_eq_inv_mul]

theorem h_quad (hf : ContDiffAt ℝ 2 f x) (v : H n) :
    h (matrix f x) v v = (↑(quad f x v) : ℂ) := by
  rw [Strict.matrix,← levi_matrix (smooth_lift hf),quad_real]
  exact form_real_diag hf v

theorem pd (hf : ContDiffAt ℝ 2 f x) :
    (matrix f x).PosDef ↔ ∀ v : H n,v ≠ 0 → 0 < quad f x v := by
  simp only [positive_directions hf,h_quad hf,Complex.zero_lt_real]

theorem psd (hf : ContDiffAt ℝ 2 f x) :
    (matrix f x).PosSemidef ↔ ∀ v : H n,0 ≤ quad f x v := by
  rw [← lines_iff_posSemidef (hermitian hf)]
  exact forall_congr' fun v ↦ by rw [show h (hessian (lift f) x) v v = _ from h_quad hf v,Complex.zero_le_real]

theorem strict_at (hf : ContDiffAt ℝ 2 f x) :
    StrictAt (Plane.ofReal f) x ↔ ∀ v : H n,v ≠ 0 → 0 < quad f x v :=
  (strict_iff_at hf).trans (pd hf)

def outer (χ : E → ℝ) (F : H n → E) (x v : H n) :=
  (Convexity.hessian χ (F x) (fderiv ℝ F x v) (fderiv ℝ F x v) +
    Convexity.hessian χ (F x) (fderiv ℝ F x (Complex.I • v)) (fderiv ℝ F x (Complex.I • v))) / 4

theorem quad_comp (hχ : ContDiffAt ℝ 2 χ (F x)) (hf : ContDiffAt ℝ 2 F x) (v : H n) :
    quad (χ ∘ F) x v = fderiv ℝ χ (F x) (quad F x v) + outer χ F x v := by
  rw [quad_real,sndD_comp hχ hf,sndD_comp hχ hf,quad,map_smul (fderiv ℝ χ (F x)),map_add (fderiv ℝ χ (F x)),smul_eq_mul]
  unfold outer Convexity.hessian sndD
  ring

theorem outer_nonneg (hχ : ContDiffOn ℝ 2 χ Ω) (hc : ConvexOn ℝ Ω χ)
    (ho : IsOpen Ω) (hx : F x ∈ Ω) (v : H n) : 0 ≤ outer χ F x v := by
  have hp := (ChapterI.proposition_4_7_i ho hc.1 hχ).mp hc _ hx
  exact div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num)

end ANNS.ChapterIII.Plurisubharmonic.Chain
