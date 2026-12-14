module

public import ANNS.ChapterI.EuclideanTestCoefficients
public import ANNS.ChapterI.SchwartzGraphDefect

/-! # I.8.63. Test forms are dense in Schwartz forms and intertwine the signed Laplacians. -/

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

def asSchwartz : Test p →ₗ[ℂ] 𝓢(E,Alt p) where
  toFun f := f.hasCompactSupport.toSchwartzMap f.contDiff
  map_add' f g := by ext1 x; rfl
  map_smul' z f := by ext1 x; rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem schwartz_dense : DenseRange (asSchwartz (E:=E) p) := by
  apply Dense.mono _ SchwartzMap.dense_hasCompactSupport
  intro f hf
  refine ⟨⟨f,f.smooth _,hf,subset_univ _⟩,?_⟩
  ext1 x
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem schwartz_laplace (x : Test p) :
    asSchwartz p (testLaplace ⊤ b p x)= -(Δ (asSchwartz p x) : 𝓢(E,Alt p)) := by
  rw [SchwartzMap.laplacian_eq_sum b]
  ext1 y
  rw [_root_.neg_apply,_root_.sum_apply]
  change testLaplace ⊤ b p x y= -_
  rw [testLaplace_eq_second_derivatives]
  congr 1

end ANNS.EuclideanGraph
