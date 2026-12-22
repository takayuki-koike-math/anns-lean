module

public import ANNS.ChapterIII.DolbeaultUnderlying
public import ANNS.ChapterIII.SectionDolbeault
public import ANNS.ChapterIII.TrivialLineSheaf

/-! # ANNS III.2.118. Vanishing of H¹ of the structure sheaf and global scalar primitives -/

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

namespace ScalarForms

open ANNS.ChapterII.Ringed.InternalHom (space scalars)

/-- We always use the same trivial line as in III.2.116. -/
abbrev line (A : Atlas X) := ProductBundle.bundle A 1

abbrev Vanishes (A : Atlas X) : Prop :=
  IsZero ((sheafCohomology (TopCat.of X) A.scalarSheaf ⊤ 1).obj (scalars (space A.functions)))

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n) (h : Vanishes A)

include b h in
theorem first_zero : Subsingleton (Dol (line A) 0 1) := by
  let e := (sheafCohomology (TopCat.of X) A.scalarSheaf ⊤ 1).mapIso (ProductBundle.lineIso A)
  have h' := (Cartan.vanishing_iff (line A).sheaf 1).mp (h.of_iso e)
  exact (additiveComparison b (line A).functionEncoding 1).injective.subsingleton

include b h in
theorem solve_form (v : (line A).Form ⊤ 0 1) (hv : (line A).dbar ⊤ 0 1 v = 0) :
    ∃ u, (line A).dbar ⊤ 0 0 u = v := by
  let := first_zero b h
  exact primitive_of_subsingleton ((line A).dbar ⊤ 0) (fun _ t ↦ (line A).dbar_square t) 0 v hv

include b h in
theorem solve_distribution (v : (line A).CurrentForm ⊤ 0 1)
    (hv : (line A).currentDbar ⊤ 0 1 v = 0) :
    ∃ u, (line A).currentDbar ⊤ 0 0 u = v := by
  let := first_zero b h
  let := (toCurrents (line A) b 0 1).surjective.subsingleton
  exact primitive_of_subsingleton ((line A).currentDbar ⊤ 0)
    (fun _ t ↦ (line A).currentDbar_square t) 0 v hv

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
