module

public import ANNS.ChapterIII.ConnectedScalarCycles
public import ANNS.ChapterIII.KahlerPowersNonzero
public import ANNS.ChapterII.LocalDRPeriods
public import ANNS.ChapterI.NativeIdentityCanonicalAtlas

/-! # ANNS III.2.126. Comparison with ordinary singular cohomology via II.3.65 and the periods of I.8.54 -/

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

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
open Dolbeault
set_option maxHeartbeats 1300000


open ANNS.NativeIdentityCanonical
variable [T2Space X] [SigmaCompactSpace X]
local notation "u₁" => IsUnitaryFlat.trivial A 1

def frameConstants (g : Fundamental.Metric b) :
    LocalDeRham.constants (TopCat.of X) ≅ flatSheaf u₁ b := by
  letI := b.charted
  letI := b.real ∞
  exact (scalarFrame g).iso (scalar_rank g)

def singularComparison (g : Fundamental.Metric b) (k : ℕ) :
    Group u₁ k ≃ₗ[ℂ] ANNS.AlgebraicTopology.SingularCohomology X ℂ k := by
  letI := b.charted
  letI := b.real ∞
  let D := (ANNS.SmoothBundle.nonempty_adaptedCenters (E := H n) (Fin 1 → ℂ)
    (Bundle.Trivial X (Fin 1 → ℂ))).some
  let e := ((LocalDeRham.H (TopCat.of X) k).mapIso (frameConstants g)).toLinearEquiv
  exact ((sheafComparison u₁ b k).symm.trans e.symm).trans
    (constantsSingular (M := TopCat.of X) (cocycle X 1) (flat X 1)
      (atlas X 1 (H n)) (ANNS.NativeIdentityCanonical.transitions X 1) D k)

def singularBetti (X : Type) [TopologicalSpace X] (k : ℕ) :=
  Module.finrank ℂ (ANNS.AlgebraicTopology.SingularCohomology X ℂ k)

include g in
theorem betti_eq (k : ℕ) : betti A k = singularBetti X k :=
  (singularComparison g k).finrank_eq

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
