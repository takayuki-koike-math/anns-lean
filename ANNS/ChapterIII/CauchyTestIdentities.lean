module

public import ANNS.ChapterIII.CauchyTestMap
public import ANNS.ChapterIII.VanishingProduct
public import ANNS.ChapterIII.LeviConjugate

/-! # ANNS III.2.114. The cutoff produces no transverse commutator on the test side -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open ANNS.ChapterII.CauchyOperator OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open Plurisubharmonic.PotentialCurrent

namespace Window

variable (c : Window Ω V)

theorem test_cancel (i : Fin n) (ψ : Test V) :
    c.onTestCLM i (partialOp (TestOp V) .anti i ψ) =
      (TestFunction.monoCLM ℂ ψ : Test Ω) := by
  apply TestFunction.ext
  intro z
  change c.onTest i _ z = _
  rw [onTest_apply,extend_eq c.le,
    show ⇑(partialOp (TestOp V) .anti i ψ) = fun z ↦ Db ψ z (e i) from funext (partial_test i ψ),
    solveOne_partial i ψ.contDiff ψ.hasCompactSupport]
  by_cases hz : z ∈ V
  · rw [c.one z hz,one_mul]
  simp [ψ.zero_on_compl hz]

theorem vanishing_term (hij : i ≠ j) (ψ : Test V) (z : H n) :
    Db c.χ z (e j) * solveOne i ψ z = 0 := by
  by_cases he : ∀ w : ℂ,ψ (z+w • e i) = 0
  · rw [solveOne_zero i he,mul_zero]
  push Not at he
  obtain ⟨w,hw⟩ := he
  have hm := ψ.tsupport_subset (subset_tsupport ψ hw)
  have hf := c.flat hij _ hm (-w)
  simp only [neg_smul,add_neg_cancel_right] at hf
  rw [hf,zero_mul]

theorem test_commute (hij : i ≠ j) (ψ : Test V) :
    partialOp (TestOp Ω) .anti j (c.onTestCLM i ψ) =
      c.onTestCLM i (partialOp (TestOp V) .anti j ψ) := by
  apply TestFunction.ext
  intro z
  rw [partial_test]
  change Db (fun y ↦ c.χ y * solveOne i ψ y) z (e j) = c.onTest i _ z
  rw [Levi.Db_mul (c.χ.contDiff.differentiable (by simp) z)
    ((solveOne_smooth i ψ.contDiff ψ.hasCompactSupport).differentiable (by simp) z),
    c.vanishing_term hij,zero_add,onTest_apply,solveOne_Db i ψ.contDiff ψ.hasCompactSupport,
    show ⇑(partialOp (TestOp V) .anti j ψ) = fun z ↦ Db ψ z (e j) from funext (partial_test j ψ)]

end Window

end ANNS.ChapterIII.LocalDolbeault
