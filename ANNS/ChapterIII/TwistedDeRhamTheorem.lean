module

public import ANNS.ChapterIII.FlatCycleComparison
public import ANNS.ChapterIII.FlatSheafResolution
public import ANNS.ChapterIII.DolbeaultUnderlying

/-! # ANNS III.2.126. II.3.65 and II.3.83 in the analytic atlas model, in every degree -/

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


variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n)

def sheafComparison (k : ℕ) :
    (LocalDeRham.H (TopCat.of X) k).obj (flatSheaf u b) ≃ₗ[ℂ] Group u k := by
  letI := b.charted
  letI := b.real ∞
  let e : (LocalDeRham.H (TopCat.of X) k).obj (flatSheaf u b) ≃ₗ[ℂ] pieceCohomology u k :=
    (diagram u b).ordinary (resolution u b) k
  exact e.trans (groupEquiv u k)

abbrev flatAbelian :=
  (SheafOfModules.toSheaf (LocalDeRham.Coeff (TopCat.of X))).obj (flatSheaf u b)

def abelianComparison (k : ℕ) : (flatAbelian u b).H k ≃+ Group u k :=
  (Underlying.compare (X := TopCat.of X) (flatSheaf u b) k).symm.trans
    (sheafComparison u b k).toAddEquiv

abbrev flatVector := LocalDeRham.Vector.sheaf (TopCat.of X) (flatSheaf u b)

def flatSections (U : Opens X) :
    (flatVector u b).obj.obj (Opposite.op U) ≃ₗ[ℂ]
      LinearMap.ker (differential u.metric U 0) := by
  letI := b.charted
  letI := b.real ∞
  exact VectorResolution.closedSections (diagram u b) U

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
