module

public import ANNS.ChapterII.RingedDiffeomorphism
public import Mathlib.Geometry.RingedSpace.OpenImmersion

/-! # II.3.97. Restriction and transport of function values along open immersions -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


open scoped Manifold ContDiff
open Topology Filter

namespace LocRingSpC
open LocallyRingedSpace.IsOpenImmersion
variable {X Y : LocRingSpC}


theorem value_res {U V : Opens X.space} (k : U ≤ V) (s : Sections X.space V) (x : U) :
    X.value x (X.space.presheaf.map (homOfLE k).op s) = X.value (U := V) ⟨x,k x.property⟩ s :=
  congrArg (X.germValue x.val)
    (X.space.presheaf.germ_res_apply (homOfLE k) x.val x.property s)

def throughOpen {Z : LocallyRingedSpace.{0}} (f : Z ⟶ X.space) [LocallyRingedSpace.IsOpenImmersion f] : LocRingSpC where
  space := Z
  scalar := (f.c.app (op ⊤)).hom.comp X.scalar
  residue_surj y := by
    intro z
    have : IsIso (f.stalkMap y) := inferInstanceAs (IsIso (f.toHom.stalkMap y))
    obtain ⟨a,rfl⟩ := Z.residue_surjective y z
    obtain ⟨b,rfl⟩ := (ConcreteCategory.isIso_iff_bijective (f.stalkMap y)).mp this |>.2 a
    obtain ⟨c,hc⟩ := X.residue_surj (f.base y) (X.space.residue (f.base y) b)
    use c
    exact (LocallyRingedSpace.Γevaluation_naturality_apply f y (X.scalar c)).symm.trans
      ((congrArg (LocallyRingedSpace.residueFieldMap f y) hc).trans
        (ConcreteCategory.congr_hom
          (LocallyRingedSpace.residue_comp_residueFieldMap_eq_stalkMap_comp_residue f y) b))

abbrev restrict (X : LocRingSpC) (U : Opens X.space) : LocRingSpC :=
  throughOpen (X := X) (X.space.ofRestrict U.isOpenEmbedding)

def inclusion (X : LocRingSpC) (U : Opens X.space) : X.restrict U ⟶ X :=
  ⟨X.space.ofRestrict U.isOpenEmbedding,fun _ ↦ rfl⟩

variable (f : X ⟶ Y) [H : LocallyRingedSpace.IsOpenImmersion f.val]

abbrev imageOpen (U : Opens X.space) := (opensFunctor f.val).obj U

def extend (U : Opens X.space) : Sections X.space U →+* Sections Y.space (imageOpen f U) :=
  (invApp f.val U).hom

theorem value_extend (U : Opens X.space) (s : Sections X.space U) (x : U) :
    Y.value (U := imageOpen f U) ⟨f.val.base x.val,⟨x.val,x.property,rfl⟩⟩ (extend f U s) =
    X.value x s := by
  let k : U ≤ (Opens.map f.val.base).obj (imageOpen f U) := fun z hz ↦ ⟨z,hz,rfl⟩
  have hh : f.val.c.app (op (imageOpen f U)) (extend f U s) =
      X.space.presheaf.map (homOfLE (show (Opens.map f.val.base).obj (imageOpen f U) ≤ U from
        fun z ⟨w,hw,e⟩ ↦ (H.base_open.injective e) ▸ hw)).op s :=
    ConcreteCategory.congr_hom (invApp_app f.val U) s
  rw [← remark_3_95 f (V := imageOpen f U) ⟨x.val,k x.property⟩,hh,value_res]

end LocRingSpC
end ANNS.ChapterII.Ringed
