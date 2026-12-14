module

public import ANNS.ChapterI.HodgeBundleOperators

/-! # Transfer square form operators to the general bundle calculus without changing the symbol
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.Hodge
open EllipticLocal CoordinatePDE SmoothFields SmoothPartials BundleConnection SmoothBundle.CoordinateCover

open scoped Bundle ComplexConjugate
variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) B)
    {p q t m l : ℕ}

attribute [local instance] modelGroup modelReal modelComplex oneGroup oneReal oneComplex

attribute [local instance] altGroup


namespace Operator

variable {A} (P : Operator A p p m)

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem realize (j : A.Index) :
    ∃ S : Coefficients n (rank n r p) m,SmoothCoefficients (A.chart j).target S ∧
      (∀ f,EqOn ((A.formCover (Fin p)).coordinateValue (P.map f) j)
        (applyOperator S ((A.formCover (Fin p)).coordinateValue f j)) (A.chart j).target) ∧
      ∀ y ∈ (A.chart j).target,∀ ξ v,symbol S y (realCovector ξ) v =
        (P.matrix j).principal y ξ v := by
  obtain ⟨S,hS,h,hξ⟩ := System.realizes (A.chart j).open_target (P.smooth j)
  exact ⟨S,hS,fun f ↦ (P.apply f j).trans
    (h _ ((A.formCover (Fin p)).coordinateValue_smooth f j)).symm,hξ⟩

def toPDE : (A.formCover (Fin p)).DifferentialOperator m where
  map := P.map
  coefficients j := (P.realize j).choose
  smooth j := (P.realize j).choose_spec.1
  expression f j _ hy := (P.realize j).choose_spec.2.1 f hy

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem toPDE_symbol (j : A.Index) {y : Chart n} (hy : y ∈ (A.chart j).target)
    (ξ : Chart n) (u : Column n r p) :
    symbol (P.toPDE.coefficients j) y (realCovector ξ) u = (P.matrix j).principal y ξ u :=
  (P.realize j).choose_spec.2.2 y hy ξ u

end Operator

end ANNS.Hodge
