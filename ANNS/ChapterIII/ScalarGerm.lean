module

public import ANNS.ChapterIII.SubspaceMap

/-! # ANNS III.2.34. The canonical complex algebra structure in every local ring -/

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

namespace LocalCoordinates

open Atlas

variable {Ω : Opens (H n)} {Δ : Opens (H m)}

def globalGerm (R : LocRingSpC) (x : R.space) : Sections R.space ⊤ →+* LocalRing R x :=
  (R.space.presheaf.germ ⊤ x trivial).hom

def scalar (R : LocRingSpC) (x : R.space) : ℂ →+* LocalRing R x :=
  (globalGerm R x).comp R.scalar

theorem scalar_value (R : LocRingSpC) (x : R.space) (a : ℂ) :
    R.germValue x (scalar R x a) = a := (R.residueEquiv x).symm_apply_apply _

theorem remove_constant (R : LocRingSpC) (x : R.space) (f : LocalRing R x) :
    f - scalar R x (R.germValue x f) ∈ IsLocalRing.maximalIdeal (LocalRing R x) := by
  rw [← R.germValue_eq_zero,map_sub,scalar_value,sub_self]

abbrev pull (f : R ⟶ T) : Sections T.space ⊤ →+* Sections R.space ⊤ :=
  (f.val.c.app (op ⊤)).hom

abbrev localMap (f : R ⟶ T) (p : R.space) :
    LocalRing T (f.val.base p) →+* LocalRing R p := (f.val.stalkMap p).hom

theorem local_global (f : R ⟶ T) (p : R.space) (s : Sections T.space ⊤) :
    localMap f p (globalGerm T (f.val.base p) s) = globalGerm R p (pull f s) :=
  PresheafedSpace.stalkMap_germ_apply f.val.toHom ⊤ p trivial s

theorem local_scalar (f : R ⟶ T) (p : R.space) (a : ℂ) :
    localMap f p (scalar T (f.val.base p) a) = scalar R p a :=
  (local_global f p _).trans (congrArg (globalGerm R p) (f.property a))

theorem value_pull (f : R ⟶ T) (p : R.space) (s : Sections T.space ⊤) :
    R.germValue p (globalGerm R p (pull f s)) = T.germValue (f.val.base p)
      (globalGerm T (f.val.base p) s) :=
  LocRingSpC.remark_3_95 f (V := ⊤) ⟨p,trivial⟩ s

end LocalCoordinates

end ANNS.ChapterIII.ComplexGeometry
