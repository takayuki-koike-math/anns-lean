module

public import ANNS.ChapterIII.DolbeaultInclusionIso
public import ANNS.ChapterIII.ResolutionCoefficients

/-! # ANNS III.2.116. Comparison with cohomology of the holomorphic section sheaf -/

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

abbrev sheafH (q : ℕ) :=
  (LocalDeRham.Vector.ordinaryGroup (TopCat.of X) q).obj P.sectionSheaf

abbrev sheafHc [T2Space X] (q : ℕ) :=
  (LocalDeRham.Vector.compactGroup (TopCat.of X) q).obj P.sectionSheaf

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n) (p : ℕ)

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (ComplexTangent.H s) W)] {Q : Presentation A W s}
variable {P p} (C : P.Encoding Q p)

variable (q : ℕ)

def toVector :
    (LocalDeRham.H (TopCat.of X) q).obj (coeff P b p) ≃ₗ[ℂ] sheafH Q q := by
  letI := b.charted
  letI := b.real ∞
  exact (VectorResolution.ordinaryIso (diagramA P b p) Q.sectionSheaf (sheafIso b C) q).toLinearEquiv

def toVectorC :
    (LocalDeRham.Hc (TopCat.of X) q).obj (coeff P b p) ≃ₗ[ℂ] sheafHc Q q := by
  letI := b.charted
  letI := b.real ∞
  exact (VectorResolution.supportIso (diagramA P b p) Q.sectionSheaf (sheafIso b C) q).toLinearEquiv

def formsToSheaf : Dol P p q ≃ₗ[ℂ] sheafH Q q :=
  (ordinaryA P b p q).symm.trans (toVector b C q)

def formsToSheafC : Dolc P b p q ≃ₗ[ℂ] sheafHc Q q :=
  (supportA P b p q).symm.trans (toVectorC b C q)

def currentsToSheaf : DolK P p q ≃ₗ[ℂ] sheafH Q q :=
  (ordinaryK P b p q).symm.trans (toVector b C q)

def currentsToSheafC : DolKc P b p q ≃ₗ[ℂ] sheafHc Q q :=
  (supportK P b p q).symm.trans (toVectorC b C q)

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
