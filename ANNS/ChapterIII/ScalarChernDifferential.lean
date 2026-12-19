module

public import ANNS.ChapterIII.FlatDoubleLemma
public import ANNS.ChapterIII.UnitaryHodgeSymmetry
public import ANNS.ChapterIII.SmoothGlobalPotential

/-! # ANNS III.2.125. Identification of the scalar double complex with the flat connection -/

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

namespace Smooth

variable {b : A.Pure n} (g : Fundamental.Metric b)
set_option maxRecDepth 6800
open Bidegree.WithFrame.Connection


abbrev flatLine (A : Atlas X) : (line A).IsUnitaryFlat := IsUnitaryFlat.trivial A 1

theorem standard_metric (a : (line A).Display) :
    (flatLine A).metric.M (standard a) = 1 := by
  have e : IsUnitaryFlat.adapted a () = standard a := by
    let E : (line A).U () = ⊤ := rfl
    have h : a.base ⊓ (line A).U () = a.base := by rw [E,inf_top_eq]
    unfold IsUnitaryFlat.adapted standard
    congr 1
  rw [← e]
  exact (flatLine A).identity_matrix a ()

theorem flat_hol (v : Sections A U p q) :
    Hodge.hol (flatLine A).metric U ((line A).asMixed U p q v) =
      (line A).asMixed U (p+1) q (hol v) := by
  let z := Hodge.hol (flatLine A).metric U ((line A).asMixed U p q v)
  let y : Sections A U (p+1) q :=
    ⟨z.val,z.property,Hodge.hol_type _ (v := (line A).asMixed U p q v) v.property.2⟩
  have e : y = hol v := by
    apply coeff_ext
    intro a ha
    rw [coeff_hol]
    exact Partners.hol_identity (flatLine A).metric (a := ⟨standard a,ha⟩)
      (standard_metric a) ((line A).asMixed U p q v) 0
  exact congrArg ((line A).asMixed U (p+1) q) e

theorem flat_anti (v : Sections A U p q) :
    Hodge.anti (line A) U ((line A).asMixed U p q v) =
      (line A).asMixed U p (q+1) (anti v) := rfl

end Smooth

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
