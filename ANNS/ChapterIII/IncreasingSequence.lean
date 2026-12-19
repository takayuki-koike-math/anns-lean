module

public import ANNS.ChapterIII.LineL2Maximal
public import ANNS.ChapterIII.SingularPairingClass

/-! # ANNS III.2.113. Increasing smooth line metrics and the singular density -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

/-- The approximation and its limit refer to the same metric at almost every point.
The choice of a.e. representative of the correction is immaterial. -/
structure IncreasesTo (a : ℕ → P.Metric) (s : P.SingularMetric) : Prop where
  mono : ∀ ⦃i j : ℕ⦄, i ≤ j → Lighter (a i) (a j)
  limit : ∀ᵐ x ∂dV g,Tendsto (fun i ↦ (a 0).ratio (a i) x) atTop
    (𝓝 (bundleWeight (a 0) s x))

variable {a : ℕ → P.Metric} {s : P.SingularMetric}

omit [T2Space X] in
theorem IncreasesTo.below (ha : IncreasesTo g a s) (i : ℕ) :
    ∀ᵐ x ∂dV g,(a 0).ratio (a i) x ≤ bundleWeight (a 0) s x := by
  filter_upwards [ha.limit] with x hx
  exact Monotone.ge_of_tendsto (fun _ _ hij ↦ (ha.mono hij).le x _) hx i

omit [T2Space X] in
theorem IncreasesTo.congr (ha : IncreasesTo g a s) {t : P.SingularMetric} (he : s.Equivalent t) :
    IncreasesTo g a t := by
  refine ⟨ha.mono,?_⟩
  filter_upwards [ha.limit,bundleWeight_ae g (a 0) he] with _ hx heq
  rwa [← heq]

def singularMass (s : P.SingularMetric) (u : L2Forms g h p q) (x : X) : ℝ :=
  bundleWeight h s x * ‖sectionOf g h u x‖ ^ 2

theorem singularMass_nonnegative (s : P.SingularMetric) (u : L2Forms g h p q) (x : X) :
    0 ≤ singularMass g h s u x := mul_nonneg (bundleWeight_pos h s x).le (sq_nonneg _)

theorem singularMass_measurable (s : P.SingularMetric) (u : L2Forms g h p q) :
    AEStronglyMeasurable (singularMass g h s u) (dV g) :=
  (bundleWeight_measurable g h s).aestronglyMeasurable.mul
    (Represents.square g h (sectionOf_rep g h u)).1.aestronglyMeasurable

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
