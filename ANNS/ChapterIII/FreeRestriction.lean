module

public import ANNS.ChapterIII.FiniteDirectSums
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! # ANNS III.1.40. Restriction of finite free modules and kernels on a slice -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Coherence
open ChapterII.SheafModules
open Oka.SiteSections

variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {M : SheafOfModules.{0} R} {U V W : Opens X} {x : X} {I : Type}

open SheafOfModules

local instance over_additive : (overFunctor R U).Additive where
  map_add := by intros; rfl

/-- Restricting a finite free module to an open is free of the same rank. -/
def freeOverIso (R : RingSheaf X) (U : Opens X) (I : Type) [Finite I] :
    free (R := R.over U) I ≅ (free (R := R) I).over U :=
  mapFreeIso (overFunctor R U) I (Iso.refl _)

variable {J : Type} [Finite I]
theorem freeOverIso_basis (R : RingSheaf X) (D : Over U) (i : I) :
    (freeOverIso R U I).hom.val.app (op D) (freeBasisSection (R.over U) D i) =
      freeBasisSection R D.left i := by
  have e : ιFree i ≫ (freeOverIso R U I).hom = (overFunctor R U).map (ιFree i) := by
    rw [freeOverIso, ιFree_mapFreeIso_hom,Iso.refl_hom,Category.id_comp]
  exact congrArg (fun f ↦ f.val.app (op D) (1 : Coeff R D.left)) e

/-- Categorical version of III.1.40, including maps whose source or target is zero. -/
theorem kernel_free_finiteType [Finite J] (h : CoherentRing R)
    (f : free (R := R.over U) I ⟶ free J) : (kernel f).IsFiniteType := by
  classical
  let _ := Fintype.ofFinite I
  let g := f ≫ (freeOverIso R U J).hom
  have e := (morphism_iff g).mp ((coherent_free h J).relations _)
  exact site_isFiniteType_of_iso (kernelCompMono f (freeOverIso R U J).hom) e

theorem kernel_free [Finite J] (h : CoherentRing R)
    (f : free (R := R.over U) I ⟶ free J) :
    LocallyFinitelyGenerated ((Slice.realize R U).obj (kernel f)) :=
  (Slice.locallyFinitelyGenerated_iff _).mpr (kernel_free_finiteType h f)

end ANNS.ChapterIII.Coherence
