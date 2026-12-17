module

public import ANNS.ChapterIII.WirtingerPartials
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity

/-! # ANNS III.1, pp.365–366, 370. Holomorphic and real Jacobians, including (124) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Jacobian

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n m k : ℕ} {F : H n → H m} {G : H m → H k} {g : H m → ℂ} {x : H n}

/-- Target coordinates index rows and source coordinates index columns. -/
def hol (F : H n → H m) (x : H n) : Matrix (Fin m) (Fin n) ℂ :=
  LinearMap.toMatrix' (fderiv ℂ F x).toLinearMap

theorem hol_apply (F : H n → H m) (x : H n) (i : Fin m) (j : Fin n) :
    hol F x i j = fderiv ℂ F x (e j) i := LinearMap.toMatrix'_apply _ _ _

theorem hol_coord (hf : DifferentiableAt ℂ F x) (i : Fin m) (j : Fin n) :
    hol F x i j = Polydisc.coordD j (fun y ↦ F y i) x := by
  rw [hol_apply,Polydisc.coordD,fderiv_apply hf]
  rfl

theorem hol_mulVec (F : H n → H m) (x v : H n) :
    hol F x *ᵥ v = fderiv ℂ F x v := LinearMap.toMatrix'_mulVec _ _

theorem hol_comp (hG : DifferentiableAt ℂ G (F x)) (hF : DifferentiableAt ℂ F x) :
    hol (G ∘ F) x = hol G (F x) * hol F x := by
  rw [hol, fderiv_comp x hG hF]
  exact LinearMap.toMatrix'_comp (fderiv ℂ G (F x)).toLinearMap (fderiv ℂ F x).toLinearMap

theorem hol_id (x : H n) : hol id x = 1 := by
  rw [hol,fderiv_id]
  exact LinearMap.toMatrix'_id

theorem det_hol (F : H n → H n) (x : H n) :
    (hol F x).det = LinearMap.det (fderiv ℂ F x).toLinearMap :=
  LinearMap.det_toMatrix' _

theorem formula_124 {F : H n → H n} (hF : DifferentiableAt ℂ F x) :
    LinearMap.det (fderiv ℝ F x).toLinearMap = ‖(hol F x).det‖ ^ 2 := by
  rw [(hF.hasFDerivAt.restrictScalars ℝ).fderiv,det_hol]
  change LinearMap.det ((fderiv ℂ F x).toLinearMap.restrictScalars ℝ) = _
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq]

theorem positive_det {F : H n → H n} (hF : DifferentiableAt ℂ F x)
    (hd : (hol F x).det ≠ 0) : 0 < LinearMap.det (fderiv ℝ F x).toLinearMap := by
  rw [formula_124 hF]
  exact sq_pos_of_pos (norm_pos_iff.mpr hd)

end ANNS.ChapterIII.Jacobian
