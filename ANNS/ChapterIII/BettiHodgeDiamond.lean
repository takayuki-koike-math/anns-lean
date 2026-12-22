module

public import ANNS.ChapterIII.SingularHodgeComparison

/-! # ANNS III.2.126. The Hodge row formula and odd Betti parity for ordinary singular cohomology -/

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

variable [T2Space X] [CompactSpace X]

def singularDecomposition (hg : g.Kahler) (k : ℕ) :
    ANNS.AlgebraicTopology.SingularCohomology X ℂ k ≃ₗ[ℂ]
      DolPieces (ProductBundle.bundle A 1) k :=
  (singularComparison g k).symm.trans (decomposition g (IsUnitaryFlat.trivial A 1) hg k).symm

theorem singular_hodge_sum (hg : g.Kahler) (k : ℕ) :
    singularBetti X k = ∑ i ∈ Finset.range (k+1), number A i (k-i) :=
  (betti_eq g k).symm.trans (hodge_sum g hg k)

theorem odd_betti_even (hg : g.Kahler) {k : ℕ} (hk : Odd k) : Even (singularBetti X k) :=
  (betti_eq g k) ▸ odd_even g hg hk

theorem b_one (hg : g.Kahler) : singularBetti X 1 = 2 * number A 0 1 :=
  (betti_eq g 1).symm.trans (first_betti g hg)

theorem singular_power_ne_zero [Nonempty X] (hg : g.Kahler) {j : ℕ} (hj : j ≤ n) :
    singularComparison g (j+j) (kahlerClass g hg j) ≠ 0 :=
  fun he ↦ kahlerClass_ne_zero g hg hj
    ((singularComparison g (j+j)).injective (he.trans (map_zero _).symm))

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
