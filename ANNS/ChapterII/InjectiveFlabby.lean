module

public import ANNS.ChapterII.FlabbyModuleSheaves
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-! # ANNS II.3.63(i). Injective sheaves of modules are flabby -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

open PresheafOfModules

theorem free_mono {U V : Opens X} (i : V ⟶ U) : Mono ((free R.obj).map (yoneda.map i)) := by
  apply PresheafOfModules.mono_of_injective
  intro W
  exact Finsupp.mapDomain_injective (M := R.obj.obj W)
    (f := fun a : W.unop ⟶ V ↦ a ≫ i) (fun _ _ _ ↦ Subsingleton.elim _ _)

theorem freeRestriction (M : PresheafOfModules.{u} R.obj) {U V : Opens X} (i : V ⟶ U)
    (m : (free R.obj).obj (yoneda.obj U) ⟶ M) :
    M.map i.op (freeYonedaEquiv m) = freeYonedaEquiv ((free R.obj).map (yoneda.map i) ≫ m) := by
  have hh := (freeAdjunction R.obj).homEquiv_naturality_left (yoneda.map i) m
  rw [freeAdjunction_homEquiv,freeAdjunction_homEquiv] at hh
  exact (yonedaEquiv_naturality (freeHomEquiv m) i).trans (congrArg yonedaEquiv hh.symm)

theorem presheaf_injective_surjective (M : PresheafOfModules.{u} R.obj) [Injective M]
    {U V : Opens X} (i : V ⟶ U) : Function.Surjective (M.map i.op) := by
  intro y
  have := free_mono R i
  let m : (free R.obj).obj (yoneda.obj V) ⟶ M := freeYonedaEquiv.symm y
  refine ⟨freeYonedaEquiv (Injective.factorThru m ((free R.obj).map (yoneda.map i))),?_⟩
  rw [freeRestriction R,Injective.comp_factorThru]
  exact freeYonedaEquiv.apply_symm_apply _

theorem injective_isFlabby (F : SheafOfModules.{u} R) [Injective F] : IsFlabby R F := by
  let M := ((SheafOfModules.forget R) ⋙ restrictScalars (𝟙 R.obj)).obj F
  have hi : Injective M := (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).map_injective
    F inferInstance
  apply (isFlabby_iff_restrictions_surjective R F).mpr
  exact fun _ _ h ↦ presheaf_injective_surjective R M (homOfLE h)

end SheafModules

end ANNS.ChapterII
