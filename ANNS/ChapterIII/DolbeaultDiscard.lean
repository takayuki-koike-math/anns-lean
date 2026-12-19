module

public import ANNS.ChapterIII.DolbeaultResolutionMaps

/-! # ANNS III.2.116. Forgetting supports on forms, currents and derived sections -/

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

def discard : Dolc P b p q →ₗ[ℂ] Dol P p q := by
  letI := b.charted
  letI := b.real ∞
  exact (diagramA P b p).forget q

def discardK : DolKc P b p q →ₗ[ℂ] DolK P p q := by
  letI := b.charted
  letI := b.real ∞
  exact (diagramK P b p).forget q

theorem discard_class (v : cycles (dc P b p) q) :
    discard P b p q (classOf (dc P b p) (dc_square P b p) q v) =
      classOf (P.dbar ⊤ p) (fun _ s ↦ P.dbar_square s) q
        ⟨v.val.val,congrArg Subtype.val (show dc P b p q v.val = 0 from v.property)⟩ := rfl

theorem discard_square (v : Dolc P b p q) :
    discardK P b p q (inclusionC P b p q v) = inclusion P p q (discard P b p q v) := by
  let := b.charted
  let := b.real ∞
  exact (comparison P b p).forget_natural q v

theorem discard_resolution (x : (LocalDeRham.Hc (TopCat.of X) q).obj (coeff P b p)) :
    ordinaryA P b p q ((forgetSupport (TopCat.of X) q).app (coeff P b p) x) =
      discard P b p q (supportA P b p q x) := by
  let := b.charted
  let := b.real ∞
  exact (diagramA P b p).forget_comparison (resolutionA P b p) q x

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
