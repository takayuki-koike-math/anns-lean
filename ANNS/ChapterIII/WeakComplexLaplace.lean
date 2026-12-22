module

public import ANNS.ChapterIII.RealCurrentCoordinates

/-! # ANNS III.2.114. Distributional Cauchy–Riemann equations imply the scalar Laplace equation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open ANNS.EllipticLocal ANNS.CoordinatePDE ANNS.SmoothPartials ANNS.SmoothFields
open ComplexGeometry.Atlas.Paired
open scoped ComplexOrder
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

open ANNS.TestFunctions Complex

def CR (T : Current Ω) : Prop := ∀ i,partialOp (currentDirection Ω) .anti i T = 0

variable {T : Current Ω}

theorem CR.tests (h : CR T) (i : Fin n) (φ : Test Ω) :
    T (testDirection Ω (e i) φ) + I * T (testDirection Ω (I • e i) φ) = 0 := by
  have ht : T (partialOp (TestOp Ω) .anti i φ) = 0 := by
    rw [← neg_eq_zero,← transposed,h i]
    rfl
  change T ((1/2 : ℂ) • (testDirection Ω (e i) φ +
    I • testDirection Ω (I • e i) φ)) = 0 at ht
  rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul,mul_eq_zero] at ht
  exact ht.resolve_left (by norm_num)

theorem CR.pair (h : CR T) (i : Fin n) (φ : Test Ω) :
    T (testDirection Ω (e i) (testDirection Ω (e i) φ)) +
    T (testDirection Ω (I • e i) (testDirection Ω (I • e i) φ)) = 0 := by
  have ht := h.tests i (testDirection Ω (e i) φ)
  have hs := h.tests i (testDirection Ω (I • e i) φ)
  rw [test_comm Ω (e i) (I • e i)] at hs
  rw [eq_neg_of_add_eq_zero_left ht,eq_neg_of_add_eq_zero_left hs,mul_neg,neg_neg,
    ← mul_assoc,I_mul_I,neg_one_mul,neg_add_cancel]

theorem CR.laplacian (h : CR T) (φ : Space (realDomain Ω)) :
    asReal T (lapTest φ) = 0 := by
  rw [lapTest,map_sum,← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  rw [Fin.sum_univ_two,real_apply,real_apply,inComplex_dir,inComplex_dir,
    inComplex_dir,inComplex_dir]
  simp only [J,show ∀ j : Fin 2,finProdFinEquiv (i,j) = index i j from fun _ ↦ rfl,
    join_real,join_imag]
  exact h.pair i (inComplex Ω φ)

end ANNS.ChapterIII.LocalDolbeault
