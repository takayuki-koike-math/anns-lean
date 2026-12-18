module

public import ANNS.ChapterIII.LeviEntries
public import ANNS.ChapterIII.ComplexifyTerms
public import ANNS.ChapterI.HessianMatrix

/-! # ANNS III.2.85. Coordinates for real-valued tuples and the real Hessian from Chapter I. -/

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

def component (G : H n → R m) (i : Fin m) (x : H n) := G x i

theorem component_c2 (hg : ContDiffAt ℝ 2 G x) (i : Fin m) :
    ContDiffAt ℝ 2 (component G i) x :=
  (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).contDiffAt.comp x hg

theorem component_deriv (hg : ContDiffAt ℝ 2 G x) (i : Fin m) (v : H n) :
    fderiv ℝ (component G i) x v = fderiv ℝ G x v i := by
  let P : R m →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact congrArg (fun l : H n →L[ℝ] ℝ ↦ l v)
    (P.hasFDerivAt.comp x (hg.differentiableAt (by norm_num)).hasFDerivAt).fderiv

theorem component_second (hg : ContDiffAt ℝ 2 G x) (i : Fin m) (v w : H n) :
    sndD (component G i) x v w = sndD G x v w i :=
  sndD_linear_comp (show R m →L[ℝ] ℝ from ContinuousLinearMap.proj i) hg v w

theorem component_quad (hg : ContDiffAt ℝ 2 G x) (i : Fin m) (v : H n) :
    quad (component G i) x v = quad G x v i := by
  simp only [quad,component_second hg,Pi.smul_apply,Pi.add_apply]

def coeff (q : R m → ℝ) (p : R m) (i : Fin m) := fderiv ℝ q p (basis i)

def realMatrix (q : R m → ℝ) (p : R m) : Mat m :=
  (HessianCoordinateChange.bilinear q p).toMatrix'.map Complex.ofReal

theorem real_entry (q : R m → ℝ) (p : R m) (i j : Fin m) :
    realMatrix q p i j = (↑(sndD q p (basis i) (basis j)) : ℂ) := rfl

theorem first_sum (q : R m → ℝ) (p a : R m) :
    fderiv ℝ q p a = ∑ i, coeff q p i * a i := by
  conv_lhs => rw [← sum_basis a]
  simp only [map_sum,map_smul,smul_eq_mul,coeff,mul_comm]

theorem second_sum (q : R m → ℝ) (p a b : R m) :
    sndD q p a b = ∑ i, ∑ j, sndD q p (basis i) (basis j) * (a i*b j) := by
  unfold sndD
  conv_lhs => rw [← sum_basis a,← sum_basis b]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end ANNS.ChapterIII.Plurisubharmonic.Chain
