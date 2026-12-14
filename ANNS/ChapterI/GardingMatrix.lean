module

public import ANNS.ChapterI.GardingLocal
public import ANNS.ChapterI.EllipticHermitianBlocks

/-! # Putting a matrix density into the coefficients of the system

Both the full differential expression and the principal symbol intertwine pointwise.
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

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r (2*m)} {x : Chart n}


def leftProduct (D : Chart n → Block r) (A : Coefficients n r (2*m)) : Coefficients n r (2*m) :=
  fun z y a b ↦ ∑ d,D y a d * A z y d b

theorem leftProduct_smooth {U : Set (Chart n)} {D : Chart n → Block r}
    (hD : ∀ a b,ContDiffOn ℝ ∞ (fun y ↦ D y a b) U)
    (hA : ∀ z a b,ContDiffOn ℝ ∞ (fun y ↦ A z y a b) U) (z a b) :
    ContDiffOn ℝ ∞ (fun y ↦ leftProduct D A z y a b) U := by
  unfold leftProduct
  exact ContDiffOn.sum fun d _ ↦ (hD a d).mul (hA z d b)

theorem leftProduct_apply (D : Chart n → Block r) (A : Coefficients n r (2*m))
    (f : Chart n → Fiber r) (y : Chart n) :
    applyOperator (leftProduct D A) f y = packMatrix r (D y) (applyOperator A f y) := by
  funext a
  rw [packMatrix_apply]
  simp only [applyOperator,leftProduct,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm (f := fun d z ↦ ∑ b,D y a d *
    (A z y d b * coordinatePartial (Pi.basisFun ℝ (Fin n)) z.2 (fun y ↦ f y b) y))]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

theorem leftProduct_symbol (D : Chart n → Block r) (A : Coefficients n r (2*m))
    (x : Chart n) (ξ : Fin n → ℂ) (v : Fiber r) :
    symbol (leftProduct D A) x ξ v = packMatrix r (D x) (symbol A x ξ v) := by
  funext a
  rw [packMatrix_apply]
  simp only [symbol_apply,leftProduct,Finset.mul_sum,Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem angular_even (m : ℕ) :
    angularUnit^(2*m) = (((2*Real.pi)^(2*m)*(-1:ℝ)^m : ℝ) : ℂ) := by
  rw [angularUnit,pow_mul,mul_pow,Complex.I_sq,mul_pow,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_one,pow_mul]

theorem leftProduct_value (D : Chart n → Block r) (A : Coefficients n r (2*m))
    (x ξ : Chart n) (v : Fiber r) :
    strongValue (leftProduct D A) x ξ v = (2*Real.pi)^(2*m) * (-1:ℝ)^m *
      (gramPair (D x) (symbol A x (realCovector ξ) v) v).re := by
  rw [strongValue,leftProduct_symbol,angular_even,← Complex.re_ofReal_mul]
  conv_rhs => rw [gramPair,Finset.mul_sum,← Complex.conj_re]
  rw [map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

end ANNS.EllipticLocal
