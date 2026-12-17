module

public import ANNS.ChapterIII.TrivialPresentation
public import ANNS.ChapterIII.BundleOpenSections
public import ANNS.ChapterII.RankDescentLine

/-! # ANNS III.2.13. Sections of the trivial holomorphic line and the scalar sheaf -/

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

open RankDescent ANNS.ChapterII.Ringed.Descent.Frame
open ANNS.ChapterII.Ringed.InternalHom (space)

namespace ProductBundle

open Modules Descent

def coefficient (A : Atlas X) (T : Opens X) :
    sec (bundle A 1).sheaf T ≃ₗ[R (space A.functions) T] R (space A.functions) T :=
  (((bundle A 1).frames.e ()).coord (T := T) le_top).trans
    (RankDescent.singleton (X := space A.functions) T)

theorem coefficient_apply {T : Opens X} (a : sec (bundle A 1).sheaf T) (y : T) :
    (show A.functions.ring T from coefficient A T a).val y = (bundle A 1).predicate.ev a y 0 := by
  change (bundle A 1).read () y.val ((bundle A 1).predicate.ev a y) 0 = _
  rw [read]
  rfl

def lineIso (A : Atlas X) :
    (bundle A 1).sheaf ≅ InternalHom.scalars (space A.functions) := by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U ↦ (coefficient A U.unop).toModuleIso) ?_)
  intro T D f
  ext a
  rfl

theorem lineIso_apply {T : Opens X} (a : sec (bundle A 1).sheaf T) :
    (lineIso A).hom.val.app (Opposite.op T) a = coefficient A T a := rfl

end ProductBundle

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
