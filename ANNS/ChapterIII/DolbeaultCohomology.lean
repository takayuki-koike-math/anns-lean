module

public import ANNS.ChapterIII.DolbeaultFineResolutions
public import ANNS.ChapterII.LocalDRForget

/-! # ANNS III.2.115. The two Dolbeault complexes and the unreduced quotients -/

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
    [TopologicalSpace (TotalSpace (ComplexTangent.H r) V)]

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

abbrev Dol (p q : ℕ) :=
  Cohomology (P.dbar ⊤ p) (fun _ s ↦ P.dbar_square s) q

abbrev DolK (p q : ℕ) :=
  Cohomology (P.currentDbar ⊤ p) (fun _ s ↦ P.currentDbar_square s) q

theorem denominator_zero (p : ℕ) :
    boundaries (P.dbar ⊤ p) (fun _ s ↦ P.dbar_square s) 0 = ⊥ := rfl

theorem denominator_succ (p q : ℕ) :
    boundaries (P.dbar ⊤ p) (fun _ s ↦ P.dbar_square s) (q+1) =
      LinearMap.range (boundary (P.dbar ⊤ p) (fun _ s ↦ P.dbar_square s) q) := rfl

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n) (p q : ℕ)

abbrev compactA : Submodule ℂ (P.Form ⊤ p q) :=
  letI := b.charted
  letI := b.real ∞
  (diagramA P b p).Compact q

abbrev compactK : Submodule ℂ (P.CurrentForm ⊤ p q) :=
  letI := b.charted
  letI := b.real ∞
  (diagramK P b p).Compact q

abbrev dc : compactA P b p q →ₗ[ℂ] compactA P b p (q+1) :=
  letI := b.charted
  letI := b.real ∞
  (diagramA P b p).δc q

abbrev dcK : compactK P b p q →ₗ[ℂ] compactK P b p (q+1) :=
  letI := b.charted
  letI := b.real ∞
  (diagramK P b p).δc q

theorem dc_square (v : compactA P b p q) : dc P b p (q+1) (dc P b p q v) = 0 :=
  Subtype.ext (P.dbar_square v.val)

theorem dcK_square (v : compactK P b p q) : dcK P b p (q+1) (dcK P b p q v) = 0 :=
  Subtype.ext (P.currentDbar_square v.val)

abbrev Dolc := Cohomology (dc P b p) (dc_square P b p) q

abbrev DolKc := Cohomology (dcK P b p) (dcK_square P b p) q

theorem compact_denominator_zero :
    boundaries (dc P b p) (dc_square P b p) 0 = ⊥ := rfl

theorem compact_denominator_succ :
    boundaries (dc P b p) (dc_square P b p) (q+1) =
      LinearMap.range (boundary (dc P b p) (dc_square P b p) q) := rfl

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
