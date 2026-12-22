module

public import ANNS.ChapterIII.HodgeRowBounds
public import ANNS.ChapterIII.ProjectiveBettiBound
public import ANNS.ChapterIII.FubiniStudyMetric
public import ANNS.ChapterIII.CurvatureKahlerMetric
public import ANNS.ChapterIII.ProjectiveConnected

/-! # ANNS III.2.128. Betti bounds via Fubini–Study and the hyperplane filtration -/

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
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

open ANNS.AlgebraicTopology
open scoped ContinuousMap

variable [T2Space X] [CompactSpace X]
open Dolbeault

open ProjectiveTopology ProjectiveAtlas ProjectiveMetric

include g in
theorem finite_singular (hg : g.Kahler) (k : ℕ) :
    FiniteDimensional ℂ (SingularCohomology X ℂ k) := by
  let := finite_group g (IsUnitaryFlat.trivial A 1) hg k
  let e := singularComparison g k
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem projective_path (n : ℕ) : PathConnectedSpace (CP n) := by
  let := (pureStd n).charted
  let := standard_connected n
  let : LocallyPathConnectedSpace (CP n) := ChartedSpace.locallyPathConnectedSpace (H n) (CP n)
  exact pathConnectedSpace_iff_connectedSpace.mpr (standard_connected n)

def fs (n : ℕ) : Fundamental.Metric (pureStd n) :=
  curvatureMetric (QuotientLine.metric n) (QuotientLine.isPositive n) _

theorem fs_kahler (n : ℕ) : (fs n).Kahler :=
  curvatureMetric_kahler (QuotientLine.metric n) (QuotientLine.isPositive n) _

theorem projective_betti_le (n k : ℕ) : singularBetti (CP n) k ≤ 1 := by
  induction n generalizing k with
  | zero =>
    let := projective_path 0
    exact row_boundary (fs 0) (fs_kahler 0) (by omega)
  | succ n ih =>
    let := projective_path (n+1)
    by_cases hb : n+1+(n+1) ≤ k
    · exact row_boundary (fs (n+1)) (fs_kahler _) hb
    cases k with
    | zero =>
      exact le_of_eq ((singularCohomologyZeroComplexEquiv (CP (n+1)) ℂ).finrank_eq.trans
        (Module.finrank_self ℂ))
    | succ k =>
      obtain ⟨f,hf⟩ := hyperplane_epi n k (by omega)
      let := finite_singular (fs n) (fs_kahler n) (k+1)
      exact (betti_le_of_epi f hf).trans (ih _)

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
