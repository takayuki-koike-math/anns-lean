module

public import ANNS.ChapterIII.DolbeaultComparisonSquares
public import ANNS.ChapterIII.DolbeaultDegreeZero

/-! # ANNS III.2.116. Action on arbitrary representatives in both support conventions -/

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

variable {P}

def embedded (v : cycles (P.dbar ⊤ p) q) : cycles (P.currentDbar ⊤ p) q :=
  ⟨P.embedForm ⊤ p q v.val,by
    change P.currentDbar ⊤ p q _ = 0
    rw [P.embedForm_dbar,show P.dbar ⊤ p q v.val = 0 from v.property,map_zero]⟩

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n)

theorem current_class (v : cycles (P.dbar ⊤ p) q) :
    toCurrents P b p q (classOf (P.dbar ⊤ p) (fun _ s ↦ P.dbar_square s) q v) =
      classOf (P.currentDbar ⊤ p) (fun _ s ↦ P.currentDbar_square s) q (embedded v) := by
  rw [inclusion_eq]
  rfl

def embeddedC (v : cycles (dc P b p) q) : cycles (dcK P b p) q :=
  ⟨⟨P.embedForm ⊤ p q v.val.val,(embed_compact b _).mpr v.val.property⟩,by
    apply Subtype.ext
    change P.currentDbar ⊤ p q (P.embedForm ⊤ p q v.val.val) = 0
    have h := congrArg Subtype.val (show dc P b p q v.val = 0 from v.property)
    rw [P.embedForm_dbar,show P.dbar ⊤ p q v.val.val = 0 from h,map_zero]⟩

theorem current_classC (v : cycles (dc P b p) q) :
    toCurrentsC P b p q (classOf (dc P b p) (dc_square P b p) q v) =
      classOf (dcK P b p) (dcK_square P b p) q (embeddedC b v) := by
  rw [inclusionC_eq]
  rfl

theorem degree_zero_discard (E : Object A r) (p : ℕ) (v : Dolc E.data b p 0) :
    omegaZero b p E (discard E.data b p 0 v) = (omegaZeroC b p E v).val := by
  obtain ⟨u,rfl⟩ := (omegaZeroC b p E).symm.surjective v
  rw [LinearEquiv.apply_symm_apply]
  exact (Tangent.omegaEncoding b p E).kernelEquiv ⊤ |>.symm_apply_apply u.val

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
