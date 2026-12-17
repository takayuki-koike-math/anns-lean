module

public import ANNS.ChapterIII.TestWedge
public import ANNS.ChapterIII.LocalCurrentScalar

/-! # ANNS III.1.5. Smooth variable test rows on the open domain -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

open MeasureTheory Matrix Positivity
open scoped ComplexOrder Matrix

variable {n p q : ℕ} {Ω : Opens (H n)}

/-- Multiplication only uses smoothness on Ω. No extension of the multiplier
across the boundary is assumed. -/
def weighted (f : H n → ℂ) (hf : ContDiffOn ℝ ∞ f Ω) (φ : Test Ω) : Test Ω where
  toFun := f * ⇑φ
  contDiff' := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ (Ω : Set (H n))
    · exact (hf.contDiffAt (Ω.isOpen.mem_nhds hx)).mul φ.contDiff.contDiffAt
    · have he := notMem_tsupport_iff_eventuallyEq.mp
        (fun h ↦ hx (φ.tsupport_subset h) : x ∉ tsupport φ)
      apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [he] with y hy
      simp only [Pi.mul_apply,hy,Pi.zero_apply,mul_zero]
  hasCompactSupport' := φ.hasCompactSupport.mul_left
  tsupport_subset' := tsupport_mul_subset_right.trans φ.tsupport_subset

theorem weighted_apply (f : H n → ℂ) (hf : ContDiffOn ℝ ∞ f Ω) (φ : Test Ω) (x : H n) :
    weighted f hf φ x = f x * φ x := rfl

def barTest (φ : Test Ω) : Test Ω :=
  TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap φ

@[simp] theorem barTest_apply (φ : Test Ω) (x : H n) : barTest φ x = conj (φ x) := rfl

@[simp] theorem barTest_barTest (φ : Test Ω) : barTest (barTest φ) = φ :=
  TestFunction.ext fun _ ↦ conj_conj _

def SmoothRows (Ω : Opens (H n)) (A : H n → Matrix (Fin q) (Fin n) ℂ) : Prop :=
  ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) Ω

variable (b : Fin p ⊕ Fin q ≃ Fin n)
    {A : H n → Matrix (Fin q) (Fin n) ℂ}

theorem smooth_detRows (hA : SmoothRows Ω A) (R : Matrix (Fin p) (Fin n) ℂ) :
    ContDiffOn ℝ ∞ (fun x ↦ (rows b R (A x)).det) Ω := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro i _
  simp only [rows, submatrix_apply, id_eq]
  cases b.symm (σ i) with
  | inl j => exact contDiffAt_const
  | inr j => exact (hA j i).contDiffAt (Ω.isOpen.mem_nhds hx)

def weight (R S : Matrix (Fin p) (Fin n) ℂ) (A : H n → Matrix (Fin q) (Fin n) ℂ) (x : H n) : ℂ :=
  (rows b R (A x)).det * conj (rows b S (A x)).det

theorem smooth_weight (hA : SmoothRows Ω A) (R S : Matrix (Fin p) (Fin n) ℂ) :
    ContDiffOn ℝ ∞ (weight b R S A) Ω := (smooth_detRows b hA R).mul
  (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (smooth_detRows b hA S))

end ANNS.ChapterIII.Bidegree
