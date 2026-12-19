module

public import ANNS.ChapterIII.DolbeaultCohomology
public import ANNS.ChapterIII.ResolutionSections
public import ANNS.ChapterIII.OmegaDolbeault

/-! # ANNS III.2.116. The augmentation identifies the kernel sheaf with holomorphic sections -/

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

open VectorResolution

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n) (p : ℕ)

abbrev coeff : SheafOfModules.{0} (Coeff (TopCat.of X)) :=
  letI := b.charted
  letI := b.real ∞
  (diagramA P b p).H0

abbrev resolved := LocalDeRham.Vector.sheaf (TopCat.of X) (coeff P b p)

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (ComplexTangent.H s) W)] {Q : Presentation A W s}
variable {P p} (C : P.Encoding Q p)

def encode (U : Opens X) :
    Q.HolSections U ≃ₗ[ℂ] (resolved P b p).obj.obj (Opposite.op U) := by
  letI := b.charted
  letI := b.real ∞
  exact (C.kernelEquiv U).trans (closedSections (diagramA P b p) U).symm

theorem read_encode (U : Opens X) (u : Q.HolSections U) :
    letI := b.charted
    letI := b.real ∞
    VectorResolution.read (diagramA P b p) U (encode b C U u) = C.toForm U u := by
  let := b.charted
  let := b.real ∞
  exact congrArg Subtype.val ((closedSections (diagramA P b p) U).apply_symm_apply
    (C.kernelEquiv U u))

theorem encode_natural (h : T ≤ U) (u : Q.HolSections U) :
    encode b C T (Q.resHol h u) =
      (resolved P b p).obj.map (homOfLE h).op (encode b C U u) := by
  let := b.charted
  let := b.real ∞
  apply VectorResolution.read_injective (diagramA P b p) T
  rw [read_encode,VectorResolution.read_restrict,read_encode]
  exact C.natural h u

def sheafIso : Q.sectionSheaf ≅ resolved P b p := by
  refine (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun U ↦ (encode b C U.unop).toModuleIso) ?_)
  intro U T f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact encode_natural b C f.unop.le

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
