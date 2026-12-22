module

public import ANNS.ChapterIII.NemirovskiTangent

/-! # ANNS III.2.191. The two-dimensional Monge–Ampère identity for a function of a defining function. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4600
open ComplexTangent Hypersurface Defining OneOne Wirtinger Levi Jet
open Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.Chain
open Filter Set Function
open scoped Real Topology ContDiff ComplexOrder ComplexConjugate Matrix
variable {f g : H 2 → ℝ} {x y : H 2} {M U : Set (H 2)} {q : ℝ → ℝ} {s t : ℝ}

theorem tangential_h (hf : ContDiffAt ℝ 2 f x) :
    (tangential f x : ℂ) = h (matrix f x) (tangentVector f x) (tangentVector f x) :=
  (h_quad hf _).symm

theorem det_rank_one (hf : ContDiffAt ℝ 2 f x) (a b : ℝ) :
    (a • matrix f x + b • rankOne f x).det =
      (a : ℂ)^2 * (matrix f x).det + ((a*b*tangential f x : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul,tangential_h hf,h_matrix,Matrix.det_fin_two,Matrix.det_fin_two]
  simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,rankOne,
    Matrix.vecMulVec_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.star_apply,
    Complex.star_def,tangentVector,Matrix.cons_val_zero,Matrix.cons_val_one,map_neg,Complex.ofReal_mul]
  ring

theorem det_chain (hf : ContDiffAt ℝ 2 f x) (hq : ContDiffAt ℝ 2 q (f x)) :
    (matrix (q ∘ f) x).det = (↑(deriv q (f x)) : ℂ)^2 * (matrix f x).det +
      ((deriv q (f x) * deriv (deriv q) (f x) * tangential f x : ℝ) : ℂ) := by
  rw [scalar_matrix hf hq]
  exact det_rank_one hf _ _

def monge (f : H 2 → ℝ) (x : H 2) : ℝ := (matrix f x).det.re

theorem monge_nonneg (hp : (matrix f x).PosSemidef) : 0 ≤ monge f x :=
  (Complex.nonneg_iff.mp hp.det_nonneg).1

theorem monge_chain (hf : ContDiffAt ℝ 2 f x) (hq : ContDiffAt ℝ 2 q (f x)) :
    monge (q ∘ f) x = deriv q (f x)^2 * monge f x +
      deriv q (f x) * deriv (deriv q) (f x) * tangential f x := by
  rw [monge,monge,det_chain hf hq,← Complex.ofReal_pow,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]

end ANNS.ChapterIII.Nemirovski


