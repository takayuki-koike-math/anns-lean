module

public import ANNS.ChapterI.EllipticExpressionMatrix
public import ANNS.ChapterI.EllipticExpressionDerivatives

/-! # The distributional transpose of each variable-coefficient matrix entry

Tests act complex linearly. Derivatives affect the coefficient as well as the test.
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
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

variable {U : Set (Chart n)}
    {T T' : (Chart n → ℂ) → Chart n → ℂ} {S S' : Chart n → Chart n → ℂ}


theorem Expression.word_mul (hU : IsOpen U) {a : Chart n → ℂ}
    (ha : ContDiffOn ℝ ∞ a U) (w : List (Fin n)) :
    Expression U w.length (fun f ↦ diff w (fun y ↦ a y * f y))
      (fun x ξ ↦ a x * (w.map (realCovector ξ)).prod) := by
  induction w with
  | nil =>
    apply (Expression.atom hU [] le_rfl ha).congr (fun _ _ _ _ ↦ rfl)
    intro x _ ξ
    simp [topWord]
  | cons i w ih =>
    apply (ih.derivative hU i).congr (fun _ _ _ _ ↦ rfl)
    intro x _ ξ
    simp only [List.map_cons,List.prod_cons,realCovector]
    ring

def transposeTerm (w : List (Fin n)) (a f : Chart n → ℂ) (x : Chart n) :=
  (-1:ℂ)^w.length * diff w.reverse (fun y ↦ a y * f y) x

theorem Expression.transpose_term (hU : IsOpen U) {a : Chart n → ℂ}
    (ha : ContDiffOn ℝ ∞ a U) (w : List (Fin n)) (hw : w.length ≤ m) :
    Expression U m (transposeTerm w a)
      (fun x ξ ↦ (-1:ℂ)^m * (a x * topWord m w ξ)) := by
  have ht := (Expression.word_mul hU ha w.reverse).mul
    (a := fun _ ↦ (-1:ℂ)^w.length) contDiffOn_const
  rw [List.length_reverse] at ht
  rcases hw.eq_or_lt with h|h
  · subst m
    apply ht.congr (fun _ _ _ _ ↦ rfl)
    intro x _ ξ
    simp [topWord,List.prod_reverse]
  · apply (ht.raise hU h).congr (fun _ _ _ _ ↦ rfl)
    intro x _ ξ
    simp [topWord,h.ne]

def transposeEntry (A : Coefficients n r m) (a b : Fin r) (f : Chart n → ℂ) (y : Chart n) :=
  ∑ z,transposeTerm (canonicalWord z.2) (fun t ↦ A z t b a) f y

def transposeSystem (A : Coefficients n r m) (ψ : Fin r → Chart n → ℂ) (a : Fin r) (y : Chart n) :=
  ∑ b,transposeEntry A a b (ψ b) y

theorem SmoothCoefficients.transpose_expression (hA : SmoothCoefficients U A) (hU : IsOpen U)
    (a b : Fin r) :
    Expression U m (transposeEntry A a b) (fun y ξ ↦
      (-1:ℂ)^m * symbolMatrix A y (realCovector ξ) b a) := by
  have hw (z : JetIndex n m) : (canonicalWord z.2).length ≤ m := by
    rw [canonicalWord_length]
    exact Nat.le_of_lt_succ z.1.isLt
  apply (Expression.sum Finset.univ (fun z ↦ Expression.transpose_term hU
    (hA z b a) _ (hw z))).congr (fun _ _ _ _ ↦ rfl)
  intro y _ ξ
  rw [top_entries,Finset.mul_sum]

theorem transpose_support (A : Coefficients n r m) {K : Set (Chart n)}
    {ψ : Fin r → Chart n → ℂ} (hK : IsClosed K)
    (hψ : ∀ b,tsupport (ψ b) ⊆ K) (a : Fin r) :
    tsupport (transposeSystem A ψ a) ⊆ K := by
  apply closure_minimal _ hK
  intro y hy
  by_contra hn
  apply hy
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro z _
  apply mul_eq_zero_of_right
  exact image_eq_zero_of_notMem_tsupport (fun h ↦ hn
    (hψ b (tsupport_mul_subset_right (diff_support _ _ h))))

theorem transpose_system (hU : IsOpen U) (hA : SmoothCoefficients U A) :
    ∃ B : Coefficients n r m,SmoothCoefficients U B ∧
      (∀ ψ : Fin r → Chart n → ℂ,(∀ b,ContDiff ℝ ∞ (ψ b)) → ∀ a,
        EqOn (runSystem B ψ a) (transposeSystem A ψ a) U) ∧
      (∀ y ∈ U,∀ ξ,symbolMatrix B y (realCovector ξ) =
        (-1:ℂ)^m • (symbolMatrix A y (realCovector ξ)).transpose) ∧
      ∀ y ∈ U,EllipticAt A y → EllipticAt B y := by
  let S := fun y ξ ↦ (-1:ℂ)^m • (symbolMatrix A y (realCovector ξ)).transpose
  obtain ⟨B,hB,ht,hs⟩ := realize_entries (transposeEntry A) S (hA.transpose_expression hU)
  refine ⟨B,hB,ht,hs,?_⟩
  intro y hy h ξ hξ v w he
  have hu : IsUnit (symbolMatrix A y (realCovector ξ)) :=
    Matrix.mulVec_injective_iff_isUnit.mp (h ξ hξ)
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_transpose _).mpr hu)
  unfold symbol at he
  rw [hs y hy] at he
  unfold S at he
  rw [Matrix.toLin'_apply,Matrix.toLin'_apply,Matrix.smul_mulVec,Matrix.smul_mulVec] at he
  exact hi (smul_right_injective _ (by simp : (-1:ℂ)^m ≠ 0) he)

end ANNS.EllipticLocal
