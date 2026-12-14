module

public import ANNS.ChapterI.EuclideanTestSchwartz

/-! # I.8.63. The concrete Hilbert completion in coefficient L² has no defect. -/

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

def coefficientL2 (b : OrthonormalBasis ι ℝ E) (p : ℕ) :
    𝓢(E,Alt p) →L[ℂ] Lp (Coef p) 2 (volume : Measure E) :=
  (SchwartzMap.toLpCLM ℂ (Coef p) 2 volume).comp (SchwartzMap.postcompCLM (encode b p))

def realize (b : OrthonormalBasis ι ℝ E) (p : ℕ) :
    Test p →ₗ[ℂ] Lp (Coef p) 2 (volume : Measure E) :=
  (coefficientL2 b p).toLinearMap.comp (asSchwartz p)

theorem realize_ae (a : Test p) : (realize b p a : E → Coef p) =ᵐ[volume] (fun x ↦ encode b p (a x)) :=
  SchwartzMap.coeFn_toLp (SchwartzMap.postcompCLM (encode b p) (asSchwartz p a)) 2 volume

theorem realize_inner (a c : Test p) :
    ⟪realize b p a,realize b p c⟫_ℂ=testPair b.toBasis volume ⊤ p c a := by
  rw [L2.inner_def,testPair]
  apply integral_congr_ae
  filter_upwards [realize_ae b p a,realize_ae b p c] with x hx hy
  rw [hx,hy,encode_inner]

def space (b : OrthonormalBasis ι ℝ E) (p : ℕ) :
    Submodule ℂ (Lp (Coef p) 2 (volume : Measure E)) := (realize b p).range.topologicalClosure

instance : CompleteSpace (space b p) :=
  (realize b p).range.isClosed_topologicalClosure.completeSpace_coe

def includeTest (b : OrthonormalBasis ι ℝ E) (p : ℕ) : Test p →ₗ[ℂ] space b p :=
  (realize b p).codRestrict _ (fun a ↦ Submodule.le_topologicalClosure _ ⟨a,rfl⟩)

theorem dense : DenseRange (includeTest b p) := inclusion_dense _

theorem test_inner (a c : Test p) :
    ⟪includeTest b p a,includeTest b p c⟫_ℂ=testPair b.toBasis volume ⊤ p c a :=
  realize_inner b p a c

theorem injective : Injective (includeTest b p) := by
  intro a c he
  apply sub_eq_zero.mp
  apply (testPair_self_eq_zero b.toBasis volume ⊤ p (a-c)).mp
  rw [← test_inner,map_sub,he,sub_self,inner_zero_left]

theorem hodge_noDefect : GraphCore.NoDefect (includeTest b p) (testLaplace ⊤ b p) :=
  noDefect _ _ (dense b p) (asSchwartz p) (schwartz_dense p)
    (coefficientL2 b p) (space b p).subtype (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (schwartz_laplace b p)

end ANNS.EuclideanGraph
