module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # ANNS I.8.65 — scalar real partial derivatives for the Carleman argument
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Carleman
open Metric

abbrev X (n : ℕ) := Fin n → ℝ
abbrev Scalar (n : ℕ) := X n → ℝ
abbrev Vec (n : ℕ) := Fin n → Scalar n
abbrev Mat (n : ℕ) := Fin n → Vec n
variable {n : ℕ} {a : Mat n} {u v φ : Scalar n} {Y Z : Vec n} {x : X n}

def d (i : Fin n) (f : Scalar n) : Scalar n := fun x ↦ fderiv ℝ f x (Pi.basisFun ℝ (Fin n) i)

def Smooth (Y : Vec n) := ∀ i,ContDiff ℝ ∞ (Y i)
def Regular (a : Mat n) := (∀ i,Smooth (a i)) ∧ ∀ i j,a i j = a j i

theorem d_smooth (i : Fin n) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (d i u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem d_const (i : Fin n) (r : ℝ) : d i (fun _ ↦ r) = 0 := by
  ext x
  simp [d]

theorem d_add (i : Fin n) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : X n) :
    d i (fun y ↦ u y + v y) x = d i u x + d i v x := by
  unfold d
  rw [fderiv_fun_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]
  rfl

theorem d_mul (i : Fin n) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : X n) :
    d i (fun y ↦ u y * v y) x = d i u x * v x + u x * d i v x := by
  unfold d
  rw [fderiv_fun_mul (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]
  simp
  ring

theorem d_sum {ι : Type*} [Fintype ι] (i : Fin n) {f : ι → Scalar n}
    (h : ∀ j,ContDiff ℝ ∞ (f j)) (x : X n) :
    d i (fun y ↦ ∑ j,f j y) x = ∑ j,d i (f j) x := by
  unfold d
  rw [fderiv_fun_sum (fun j _ ↦ (h j).differentiable (by simp) x)]
  simp

theorem d_comm (hu : ContDiff ℝ ∞ u) (i j : Fin n) (x : X n) :
    d i (d j u) x = d j (d i u) x := by
  have hf := (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  unfold d
  rw [fderiv_clm_apply hf (differentiableAt_const _),
    fderiv_clm_apply hf (differentiableAt_const _)]
  simpa using ((hu.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (Pi.basisFun ℝ (Fin n) i) (Pi.basisFun ℝ (Fin n) j))

end ANNS.Carleman
