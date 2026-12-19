module

public import ANNS.ChapterIII.DolbeaultAugmentation

/-! # ANNS III.2.116. Two resolutions, with and without supports -/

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


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

open ANNS.NonnegativeCohomology

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n) (p : ℕ)

variable (q : ℕ)

def ordinaryA :
    (LocalDeRham.H (TopCat.of X) q).obj (coeff P b p) ≃ₗ[ℂ] Dol P p q := by
  letI := b.charted
  letI := b.real ∞
  exact (diagramA P b p).ordinary (resolutionA P b p) q


def supportA :
    (LocalDeRham.Hc (TopCat.of X) q).obj (coeff P b p) ≃ₗ[ℂ] Dolc P b p q := by
  letI := b.charted
  letI := b.real ∞
  exact (diagramA P b p).compactlySupported (resolutionA P b p) q


def ordinaryK :
    (LocalDeRham.H (TopCat.of X) q).obj (coeff P b p) ≃ₗ[ℂ] DolK P p q := by
  letI := b.charted
  letI := b.real ∞
  exact (diagramK P b p).ordinary (resolutionK P b p) q


def supportK :
    (LocalDeRham.Hc (TopCat.of X) q).obj (coeff P b p) ≃ₗ[ℂ] DolKc P b p q := by
  letI := b.charted
  letI := b.real ∞
  exact (diagramK P b p).compactlySupported (resolutionK P b p) q

def inclusion : Dol P p q →ₗ[ℂ] DolK P p q :=
  cohomologyMap (P.dbar ⊤ p) (fun _ v ↦ P.dbar_square v)
    (P.currentDbar ⊤ p) (fun _ v ↦ P.currentDbar_square v)
    (P.embedForm ⊤ p) (fun _ v ↦ (P.embedForm_dbar v).symm) q

def inclusionC : Dolc P b p q →ₗ[ℂ] DolKc P b p q := by
  letI := b.charted
  letI := b.real ∞
  exact (comparison P b p).inducedCompact q

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
