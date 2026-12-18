module

public import ANNS.ChapterIII.LeviCoordinates

/-! # ANNS III.2.85. Complexification of the real Hessian and the columns of the Wirtinger derivative matrix. -/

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

open ANNS.ChapterIII.Gradient.Complexification

variable {G : H n → R m} {q : R m → ℝ} {p : R m} {D₀ : Set (R m)}

theorem four_sum (a b c d : Fin m → ℝ) :
    four (∑ i,a i) (∑ i,b i) (∑ i,c i) (∑ i,d i) = ∑ i,four (a i) (b i) (c i) (d i) := by
  simp only [four,Complex.ofReal_sum,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum]

def combine (a b : R m) : H m := fun i ↦ ((a i:ℂ) - Complex.I * b i)/2

theorem four_hessian (q : R m → ℝ) (p a b c d : R m) :
    four (sndD q p a c) (sndD q p b d) (sndD q p a d) (sndD q p b c) =
      h (realMatrix q p) (combine a b) (combine c d) := by
  simp only [second_sum q p a,second_sum q p b,four_sum,h_matrix,Matrix.mulVec,dotProduct,
    Finset.mul_sum,Pi.star_apply,Complex.star_def,real_entry]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [four_mul,four_product,Complex.real_smul]
  unfold combine
  ring

def jac (G : H n → R m) (x : H n) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of (fun i ↦ row (component G i) x)

theorem jac_entry (G : H n → R m) (x : H n) (i : Fin m) (j : Fin n) :
    jac G x i j = D (lift (component G i)) x (e j) := rfl

theorem jac_col (hg : ContDiffAt ℝ 2 G x) (j : Fin n) :
    jac G x *ᵥ e j = combine (fderiv ℝ G x (e j)) (fderiv ℝ G x (Complex.I • e j)) := by
  rw [e,Matrix.mulVec_single_one]
  ext i : 1
  change del (component G i) x (e j) = _
  rw [partial_eq ((component_c2 hg i).differentiableAt (by simp)),component_deriv hg,component_deriv hg]
  rfl

end ANNS.ChapterIII.Plurisubharmonic.Chain
