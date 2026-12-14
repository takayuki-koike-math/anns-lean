module

public import ANNS.ChapterI.EllipticExpressionCore
public import ANNS.ChapterI.EllipticWeakIntegrals

/-! # Matrix action and real principal symbol from the scalar entries of a differential expression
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

def systemEntry (A : Coefficients n r m) (a b : Fin r) (f : Chart n → ℂ) (x : Chart n) : ℂ :=
  ∑ z,A z x a b * diff (canonicalWord z.2) f x

def runSystem (A : Coefficients n r m) (ψ : Fin r → Chart n → ℂ) (a : Fin r) (x : Chart n) :=
  applyOperator A (fun y b ↦ ψ b y) x a

theorem run_entries (A : Coefficients n r m) (ψ : Fin r → Chart n → ℂ) (a : Fin r) (x : Chart n) :
    runSystem A ψ a x = ∑ b,systemEntry A a b (ψ b) x := Finset.sum_comm

theorem top_entries (A : Coefficients n r m) (x ξ : Chart n) (a b : Fin r) :
    symbolMatrix A x (realCovector ξ) a b =
      ∑ z,A z x a b * topWord m (canonicalWord z.2) ξ := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single (Fin.last m)]
  · simp only [symbolMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro α _
    rw [topWord,canonicalWord_length,ite_eq_left (Fin.val_last m),
      OscillatoryJet.canonical_product,mul_comm]
    rfl
  · intro i _ hi
    have hne : i.val ≠ m := fun h ↦ hi (Fin.ext h)
    apply Finset.sum_eq_zero
    intro α _
    rw [topWord,canonicalWord_length,ite_eq_right hne,mul_zero]
  · simp

def SmoothCoefficients (U : Set (Chart n)) (A : Coefficients n r m) : Prop :=
  ∀ z a b,ContDiffOn ℝ ∞ (fun y ↦ A z y a b) U

theorem SmoothCoefficients.entry_smooth (hA : SmoothCoefficients U A) (hU : IsOpen U)
    (a b : Fin r) {f : Chart n → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (systemEntry A a b f) U :=
  ContDiffOn.sum fun z _ ↦ (hA z a b).mul (diff_smooth hU hf.contDiffOn _)

theorem SmoothCoefficients.expression (hA : SmoothCoefficients U A) (a b : Fin r) :
    Expression U m (systemEntry A a b) (fun y ξ ↦ symbolMatrix A y (realCovector ξ) a b) :=
  ⟨fun z y ↦ A z y a b,fun z ↦ hA z a b,fun _ _ _ _ ↦ rfl,
    fun y _ ξ ↦ top_entries A y ξ a b⟩

theorem realize_entries (T : Fin r → Fin r → (Chart n → ℂ) → Chart n → ℂ)
    (S : Chart n → Chart n → Matrix (Fin r) (Fin r) ℂ)
    (h : ∀ a b,Expression U m (T a b) (fun y ξ ↦ S y ξ a b)) :
    ∃ B : Coefficients n r m,SmoothCoefficients U B ∧
      (∀ ψ : Fin r → Chart n → ℂ,(∀ b,ContDiff ℝ ∞ (ψ b)) → ∀ a,
        EqOn (runSystem B ψ a) (fun y ↦ ∑ b,T a b (ψ b) y) U) ∧
      ∀ y ∈ U,∀ ξ,symbolMatrix B y (realCovector ξ) = S y ξ := by
  choose c hc he hp using h
  let B : Coefficients n r m := fun z y ↦ Matrix.of fun a b ↦ c a b z y
  refine ⟨B,fun z a b ↦ hc a b z,?_,?_⟩
  · intro ψ hψ a y hy
    rw [run_entries]
    exact Finset.sum_congr rfl fun b _ ↦ (he a b (ψ b) (hψ b) y hy).symm
  · intro y hy ξ
    ext a b
    rw [top_entries]
    exact (hp a b y hy ξ).symm

end ANNS.EllipticLocal
