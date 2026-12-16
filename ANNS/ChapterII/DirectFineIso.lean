module

public import ANNS.ChapterII.DirectFineRestriction

/-! # ANNS II.3.102. Invariance of fineness under isomorphisms -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.Modules

universe u
open SheafModules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {X : RingedSpace.{u}} {A B : Mod X}


theorem fine_of_iso (e : A ≅ B) (hb : IsFine (ring X) B) : IsFine (ring X) A := by
  intro ι U hl hu
  obtain ⟨a,ha,hs⟩ := hb ι U hl hu
  let b := fun i ↦ e.hom ≫ a i ≫ e.inv
  have comp (x : X) (i : ι) : stalkMap (ring X) x (b i) =
      stalkMap (ring X) x e.hom ≫ stalkMap (ring X) x (a i) ≫ stalkMap (ring X) x e.inv := by
    change (stalkFunctor (ring X) x).map (e.hom ≫ a i ≫ e.inv) = _
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
    rfl
  refine ⟨b,?_,?_⟩
  · intro i
    refine Set.Subset.trans (b := endSupport (ring X) B (a i)) (closure_mono ?_) (ha i)
    intro x hx h
    apply hx
    rw [comp,h,zero_comp,comp_zero]
  · intro x z
    let g := (stalkMap (ring X) x e.inv).hom
    have inj : Function.Injective g :=
      (mono_iff_injective_stalkMap e.inv).mp inferInstance x
    let w := (stalkMap (ring X) x e.hom).hom z
    have h : g w = z :=
      ConcreteCategory.congr_hom (((stalkFunctor (ring X) x).mapIso e).hom_inv_id) z
    simp_rw [comp x]
    exact ((g.toAddMonoidHom.map_finsum_of_injective inj
      (fun i ↦ (stalkMap (ring X) x (a i)).hom w)).symm.trans
        ((congrArg g (hs x w)).trans h))

end ANNS.ChapterII.Ringed.Modules
