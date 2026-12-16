module

public import ANNS.ChapterII.CechSignClass

/-! # ANNS II.3.49, II.3.79 and A.1.5. Identification of an arbitrary coefficient model. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.CechSign

universe u
open OrderedCech OrderedCech.Comparison
open Underlying
attribute [local instance] OrderedCech.has_ext enough ANNS.ChapterII.sections_additive
variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {M N : SheafOfModules.{u} R} {n : ℕ} (hu : iSup U = ⊤)


variable {F : AbSheaf X} (e : ab M ≅ F)

theorem via_iso (z : Hc (ab M) U n) :
    Underlying.via M e n (via hu M n z) = kappa F n hu (hm U e.hom n z) := by
  rw [Underlying.via_apply, kappa_natural]
  exact congrArg (Sheaf.H.map e.hom n) ((compare M n).apply_symm_apply _)

theorem via_iso_inv (z : Hc F U n) :
    (Underlying.via M e n).symm (kappa F n hu z) = via hu M n (hm U e.inv n z) := by
  apply (Underlying.via M e n).injective
  rw [AddEquiv.apply_symm_apply, Underlying.via_apply]
  have he : compare M n (via hu M n (hm U e.inv n z)) =
      Sheaf.H.map e.inv n (kappa F n hu z) :=
    ((compare M n).apply_symm_apply _).trans (kappa_natural _ hu z)
  rw [he]
  let i := (Sheaf.functorH.{u} (Opens.grothendieckTopology X) n).mapIso e
  exact (ConcreteCategory.congr_hom i.inv_hom_id (kappa F n hu z)).symm

open CategoryTheory.Abelian

theorem map_composition {P Q : AbSheaf X} (f : F ⟶ P) (g : P ⟶ Q)
    (z : Hs F n) : Sheaf.H.map g n (Sheaf.H.map f n z) = Sheaf.H.map (f ≫ g) n z := by
  change (z.comp (Ext.mk₀ f) rfl).comp (Ext.mk₀ g) rfl = z.comp (Ext.mk₀ (f ≫ g)) rfl
  rw [Ext.comp_assoc z (Ext.mk₀ f) (Ext.mk₀ g) (a₂₃ := 0) rfl rfl rfl,
    Ext.mk₀_comp_mk₀]

theorem via_map {G : AbSheaf X} (e' : ab N ≅ G) (f : M ⟶ N)
    (g : F ⟶ G) (he : e.hom ≫ g = (forgetAb R).map f ≫ e'.hom)
    (x : (D R n).obj M) :
    Sheaf.H.map g n (Underlying.via M e n x) =
      Underlying.via N e' n ((D R n).map f x) := by
  rw [Underlying.via_apply,Underlying.via_apply,compare_natural]
  rw [map_composition,map_composition,he]

end ANNS.ChapterII.CechSign
