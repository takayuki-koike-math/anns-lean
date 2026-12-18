module

public import Oka.AnalyticSpaceCohomologyFibre
public import Oka.ClosedFibreUniform
public import Oka.ClosedFibreEuler

/-! Higher cohomology of actual analytic fibres. A common bound for all degrees, upper semicontinuity and analytic jumping loci. No reducedness assumption on the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule IdealFamily _root_.Oka.Grauert.Perfect


namespace Cohomology
variable {W X Y Z : AnalyticSpace}
variable (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y)
variable (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (l : ∀ x, FlatOver f.lift M X.scalars x)

include h m l

theorem calculates : Calculates Y.T Y.scalars (dimension f M) y := by
  rw [dimensions f M h]
  exact ClosedFibre.calculates f.lift Y.scalars X.scalars X.atlas Y.atlas h m
    (RingHom.ext (reduce_constant Y)) l y

theorem upper : UpperSemicontinuous (dimension f M q) := by
  rw [dimensions f M h]
  exact ClosedFibre.upper f.lift Y.scalars X.scalars X.atlas Y.atlas h m
    (RingHom.ext (reduce_constant Y)) l Y.coherent q

theorem jump (k : ℕ) : AnalyticSubset Y.A {p | k ≤ dimension f M q p} := by
  rw [dimensions f M h]
  exact ClosedFibre.jump f.lift Y.scalars X.scalars X.atlas Y.atlas h m
    (RingHom.ext (reduce_constant Y)) l Y.coherent q k

theorem bounded : ∀ᶠ p in 𝓝 y, ∀ i, dimension f M i p ≤ dimension f M i y := by
  rw [dimensions f M h]
  exact ClosedFibre.bounded f.lift Y.scalars X.scalars X.atlas Y.atlas h m
    (RingHom.ext (reduce_constant Y)) l Y.coherent y

theorem finite_sum :
    ∃ n, ∀ᶠ p in 𝓝 y, (∀ i ≥ n, dimension f M i p = 0) ∧
      Perfect.euler (dimension f M) p =
        ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * (dimension f M i p : ℤ) := by
  rw [dimensions f M h]
  exact ClosedFibre.finite_sum f.lift Y.scalars X.scalars X.atlas Y.atlas h m
    (RingHom.ext (reduce_constant Y)) l y

theorem euler : IsLocallyConstant (Perfect.euler (dimension f M)) := by
  rw [dimensions f M h]
  exact ClosedFibre.euler f.lift Y.scalars X.scalars X.atlas Y.atlas h m
    (RingHom.ext (reduce_constant Y)) l Y.coherent

theorem partial_upper : UpperSemicontinuous (partialEuler (dimension f M) q) := by
  rw [dimensions f M h]
  exact ClosedFibre.partial_upper f.lift Y.scalars X.scalars X.atlas Y.atlas h m
    (RingHom.ext (reduce_constant Y)) l Y.coherent q

theorem partial_jump (k : ℤ) :
    AnalyticSubset Y.A {p | k ≤ partialEuler (dimension f M) q p} := by
  rw [dimensions f M h]
  exact ClosedFibre.partial_jump f.lift Y.scalars X.scalars X.atlas Y.atlas h m
    (RingHom.ext (reduce_constant Y)) l Y.coherent q k
end Cohomology
end Oka.Grauert.AnalyticSpace
