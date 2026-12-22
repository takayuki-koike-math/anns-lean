module

public import ANNS.ChapterIII.LeviEntries

/-! # ANNS III.2.85. The full one-variable chain rule in the ANNS row and column order. -/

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

variable {q : ℝ → ℝ}

theorem first_scalar (q : ℝ → ℝ) (t a : ℝ) : fderiv ℝ q t a = deriv q t * a := by
  calc
    _ = fderiv ℝ q t (a • (1:ℝ)) := by simp
    _ = _ := by rw [map_smul,fderiv_apply_one_eq_deriv,smul_eq_mul,mul_comm]

theorem second_scalar (hq : ContDiffAt ℝ 2 q t) (a b : ℝ) :
    sndD q t a b = deriv (deriv q) t * (a*b) := by
  have h := Convexity.hessian_real_apply hq 1
  rw [one_pow,one_mul] at h
  let B := Convexity.hessian q t
  calc
    _ = B (a • (1:ℝ)) (b • (1:ℝ)) := by simp; rfl
    _ = _ := by
      rw [map_smul B,smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
      unfold B
      rw [h]
      ring

theorem chain_scalar (hf : ContDiffAt ℝ 2 f x) (hq : ContDiffAt ℝ 2 q (f x)) (v w : H n) :
    form (q ∘ f) x v w = deriv q (f x) • form f x v w +
      deriv (deriv q) (f x) • (del f x v * conj (del f x w)) := by
  have hd := hf.differentiableAt (by norm_num)
  rw [mixed (hq.comp x hf),mixed hf,partial_eq hd,partial_eq hd]
  simp only [sndD_comp hq hf,second_scalar hq,first_scalar]
  rw [four_add,four_mul,four_mul,four_product]

theorem scalar_matrix (hf : ContDiffAt ℝ 2 f x) (hq : ContDiffAt ℝ 2 q (f x)) :
    matrix (q ∘ f) x = deriv q (f x) • matrix f x +
      deriv (deriv q) (f x) • rankOne f x := by
  ext i j : 1
  exact chain_scalar hf hq (e i) (e j)

theorem scalar_strict (hf : ContDiffAt ℝ 2 f x) (hq : ContDiffAt ℝ 2 q (f x))
    (hs : StrictAt (Plane.ofReal f) x) (hd : 0 < deriv q (f x))
    (hh : 0 ≤ deriv (deriv q) (f x)) : StrictAt (Plane.ofReal (q ∘ f)) x := by
  rw [strict_iff_at (hq.comp x hf),scalar_matrix hf hq]
  exact (((strict_iff_at hf).mp hs).smul hd).add_posSemidef ((rankOne_nonneg _ _).smul hh)

end ANNS.ChapterIII.Plurisubharmonic.Chain
