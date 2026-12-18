module

public import ANNS.ChapterIII.DivisorModuleSheaf

/-! # ANNS III.2.65. The inclusion O(D) ↪ M as a monomorphism of O-modules -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Twist

variable {D E : Divisor R} {f g : (M R U)ˣ} {s t : M R U}

def meromorphicGroups (R : LocRingSpC) : R.space.toTopCat.Presheaf AddCommGrpCat.{0} where
  obj T := AddCommGrpCat.of (M R T.unop)
  map i := AddCommGrpCat.ofHom (res i.unop.le).toAddMonoidHom
  map_id _ := rfl
  map_comp _ _ := rfl

def meromorphic (R : LocRingSpC) : Modules.Mod R.space.toRingedSpace := by
  let F := meromorphicGroups R
  letI (T : (Opens R.space)ᵒᵖ) : Module ((Modules.ring R.space.toRingedSpace).obj.obj T)
      (F.obj T) := inferInstanceAs (Module (Sections R.space T.unop) (M R T.unop))
  have hs : F.IsSheaf :=
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget AddCommGrpCat.{0}) F).mpr
      (TopCat.subpresheafToTypes.isSheaf (quotients R).sheafify)
  refine ⟨PresheafOfModules.ofPresheaf F ?_,hs⟩
  intro U V i a s
  change Sections R.space U.unop at a
  change M R U.unop at s
  change res i.unop.le (a • s) = cut i.unop.le a • res i.unop.le s
  rw [meromorphic_smul,map_mul,incl_cut,meromorphic_smul]

def inclusion (D : Divisor R) : sheaf D ⟶ meromorphic R where
  val := {
    app := fun U ↦ by
      let f := ModuleCat.ofHom (sections D U.unop).subtype
      exact f
    naturality := by intros; rfl }

instance mono_inclusion (D : Divisor R) : Mono (inclusion D) where
  right_cancellation := by
    intro L a b e
    ext U s
    exact Subtype.ext (congrArg (fun k : L ⟶ meromorphic R ↦ k.val.app U s) e)

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
