module

public import ANNS.ChapterI.TorusWirtingerEnergy
public import ANNS.ChapterI.LocalConvolutionTests
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # Actual complex d-bar and Euclidean Laplacian of torus lifts

The torus energy uses the same classical derivatives as periodic convolution.
The descended negative Laplacian lifts to mathlib's Euclidean negative Laplacian.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff Laplacian

namespace ANNS.TorusWirtinger
open TorusSmooth
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def complexCover {n : ℕ} (f : space (2*n)) : WeakWirtinger.Space n → ℂ :=
  ComplexTorus.lift f.val

theorem complexCover_smooth {n : ℕ} (f : space (2*n)) :
    ContDiff ℝ ∞ (complexCover f) :=
  (cover_smooth f).comp (ComplexTorus.coordinates n).contDiff

theorem complexCover_derivative {n : ℕ} (v : WeakWirtinger.Space n) (f : space (2*n)) :
    complexCover (derivative (ComplexTorus.coordinates n v) f)=
      fun x ↦ fderiv ℝ (complexCover f) x v := by
  ext x
  have h := ((cover_smooth f).differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
    (ComplexTorus.coordinates n).hasFDerivAt
  change cover (derivative (ComplexTorus.coordinates n v) f) (ComplexTorus.coordinates n x)=_
  rw [cover_derivative]
  exact (congrArg (fun L : WeakWirtinger.Space n →L[ℝ] ℂ ↦ L v) h.fderiv).symm

@[simp] theorem complexCover_add {n : ℕ} (f g : space (2*n)) :
    complexCover (f+g)=complexCover f+complexCover g := rfl
@[simp] theorem complexCover_smul {n : ℕ} (c : ℂ) (f : space (2*n)) :
    complexCover (c • f)=c • complexCover f := rfl
@[simp] theorem complexCover_neg {n : ℕ} (f : space (2*n)) :
    complexCover (-f)= -complexCover f := rfl

theorem complexCover_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → space (2*n)) :
    complexCover (∑ i ∈ s,f i)=∑ i ∈ s,complexCover (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp only [Finset.sum_insert hi,complexCover_add,ih]

theorem complexCover_dbar {n : ℕ} (j : Fin n) (f : space (2*n)) :
    complexCover (dbar j f)=LocalConvolution.dbar j (complexCover f) := by
  simp only [dbar,complexCover_smul,complexCover_add,realVector,imagVector,complexCover_derivative]
  rfl

theorem second_direction {n : ℕ} (v : WeakWirtinger.Space n) (f : space (2*n)) (x : WeakWirtinger.Space n) :
    complexCover (derivative (ComplexTorus.coordinates n v) (derivative (ComplexTorus.coordinates n v) f)) x=
      iteratedFDeriv ℝ 2 (complexCover f) x ![v,v] := by
  rw [complexCover_derivative,complexCover_derivative]
  change (fderiv ℝ (fun y ↦ fderiv ℝ (complexCover f) y v) x) v=_
  have hd := ((complexCover_smooth f).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  rw [fderiv_clm_apply hd.differentiableAt (differentiableAt_const v)]
  simpa [bilinearIteratedFDerivTwo] using
    bilinearIteratedFDerivTwo_eq_iteratedFDeriv (complexCover f) x v v

theorem complexCover_negativeLaplacian {n : ℕ} (f : space (2*n)) :
    complexCover (negativeLaplacian f)= -(Laplacian.laplacian (complexCover f)) := by
  ext x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (complexCover f) (WirtingerSobolev.realBasis n)]
  simp only [negativeLaplacian,complexCover_neg,complexCover_sum,complexCover_add,
    Pi.neg_apply,Finset.sum_apply,Pi.add_apply]
  simp only [Fintype.sum_sigma,Fin.sum_univ_two,WirtingerSobolev.realBasis_zero,
    WirtingerSobolev.realBasis_one,realVector,imagVector,second_direction]

end ANNS.TorusWirtinger
