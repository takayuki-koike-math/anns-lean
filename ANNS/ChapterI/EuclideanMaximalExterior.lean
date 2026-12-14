module

public import ANNS.ChapterI.EuclideanTestCompletion

/-! # I.8.63. The maximal exterior derivative and codifferential are mutual adjoints. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.EuclideanGraph

open Filter Topology MeasureTheory TopologicalSpace ExteriorSymbol ExteriorDerivative
open scoped InnerProductSpace SchwartzMap Laplacian Distributions ContDiff Classical ComplexConjugate
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E)
  [MeasurableSpace E] [BorelSpace E] (p : ℕ)
local notation:max "Alt " p:arg => (E [⋀^Fin p]→L[ℝ] ℂ)
local notation:max "Test " p:arg => (Tests E ℂ p ⊤)
local notation:max "Coef " p:arg => (EuclideanSpace ℂ (Fin p → ι))

def differential (b : OrthonormalBasis ι ℝ E) (p : ℕ) :
    GraphCore.Pair (Test p) (Test (p+1)) (space b p) (space b (p+1)) where
  j := includeTest b p
  k := includeTest b (p+1)
  a := (testD E ℂ p ⊤).toLinearMap
  b := (testCodifferential ⊤ b p).toLinearMap
  ibp a c := by
    rw [test_inner,test_inner]
    exact (testCodifferential_adjoint b.toBasis volume ⊤ p c a).symm

/-- The zero codifferential on functions. The second slot is a copy of the
degree zero space so that the same joint-domain theorem applies. -/
def zeroPair (b : OrthonormalBasis ι ℝ E) :
    GraphCore.Pair (Test 0) (Test 0) (space b 0) (space b 0) where
  j := includeTest b 0
  k := includeTest b 0
  a := 0
  b := 0
  ibp a c := by simp

theorem codiff_square (a : Test (p+2)) :
    testCodifferential ⊤ b p (testCodifferential ⊤ b (p+1) a)=0 := by
  let c := testCodifferential ⊤ b p (testCodifferential ⊤ b (p+1) a)
  apply (testPair_self_eq_zero b.toBasis volume ⊤ p c).mp
  change testPair b.toBasis volume ⊤ p c
    (testCodifferential ⊤ b p (testCodifferential ⊤ b (p+1) a))=0
  erw [← testD_adjoint b.toBasis volume ⊤ p c (testCodifferential ⊤ b (p+1) a),
    ← testD_adjoint b.toBasis volume ⊤ (p+1) (testD E ℂ p ⊤ c) a,testD_square,testPair_zero_left]

theorem noDefect_zero :
    GraphCore.NoDefect (includeTest b 0) ((differential b 0).laplace (zeroPair b)) := by
  intro u hu
  apply hodge_noDefect b 0 u
  intro x
  have he := hu x
  rw [GraphCore.Pair.laplace,show (zeroPair b).b ((zeroPair b).a x)=0 from rfl,add_zero] at he
  exact he

theorem adjoint (p : ℕ) :
    (differential b p).maximal.adjoint=(differential b p).dual.maximal := by
  cases p with
  | zero =>
    exact (differential b 0).single_adjoint (zeroPair b) (dense b 0) (dense b 1)
      (fun _ ↦ map_zero _) (noDefect_zero b)
  | succ p =>
    exact (differential b (p+1)).single_adjoint (differential b p).dual
      (dense b _) (dense b _) (testD_square E ℂ p ⊤) (hodge_noDefect b (p+1))

theorem adjoint_dual :
    (differential b p).dual.maximal.adjoint=(differential b p).maximal :=
  (differential b p).dual.single_adjoint (differential b (p+1))
    (dense b _) (dense b _) (codiff_square b p)
    ((differential b (p+1)).swap_noDefect (differential b p).dual rfl (hodge_noDefect b (p+1)))

end ANNS.EuclideanGraph
