module

public import ANNS.ChapterII.CechBaseLaws
public import ANNS.ChapterII.AbelianSupportsVia
public import Mathlib.Topology.Maps.Proper.Basic

/-! # ANNS II.3.69–73, II.3.79. Inverse images of supports for arbitrary base maps and coefficients. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.AbelianSupports

universe u

open OrderedCech OrderedCech.Comparison
open OrderedCech.Comparison.BaseMap
attribute [local instance] OrderedCech.has_ext enough BaseMap.additive BaseMap.left BaseMap.right
variable {X Y Z : TopCat.{u}} {Φ Φ' : Supports X} {Ψ Ψ' : Supports Y} {Ω : Supports Z}
    {F F' : AbSheaf X} {G G' : AbSheaf Y} {B : AbSheaf Z}
    (f : Y ⟶ X)


def Pulls (Φ : Supports X) (Ψ : Supports Y) : Prop :=
  ∀ ⦃K : Set X⦄, K ∈ Φ.sets → f ⁻¹' K ∈ Ψ.sets

theorem pulls_id (Φ : Supports X) : Pulls (𝟙 X) Φ Φ := fun _ h ↦ h

theorem pulls_comp (g : Z ⟶ Y) (hf : Pulls f Φ Ψ) (hg : Pulls g Ψ Ω) :
    Pulls (g ≫ f) Φ Ω := fun _ h ↦ hg (hf h)

theorem pulls_inSet (D : Set X) :
    Pulls f (Supports.inSet D) (Supports.inSet (f ⁻¹' D)) :=
  fun _ h ↦ ⟨h.1.preimage f.hom.continuous,Set.preimage_mono h.2⟩

theorem pulls_compact [T2Space X] [T2Space Y] (h : IsProperMap f) :
    Pulls f (Supports.compact X) (Supports.compact Y) :=
  fun _ e ↦ h.isCompact_preimage e

theorem support_pull (a : F ⟶ (push f).obj G) (s : S F.obj ⊤) :
    support G (sec f a ⊤ s) ⊆ f ⁻¹' support F s := by
  intro y hy
  by_contra he
  have e : TopCat.Presheaf.germ F.obj ⊤ (f y) trivial s =
      TopCat.Presheaf.germ F.obj ⊤ (f y) trivial 0 := (not_not.mp he).trans (map_zero _).symm
  obtain ⟨U,hx,i,j,h⟩ := TopCat.Presheaf.germ_eq F.obj (f y) trivial trivial _ _ e
  have h' : res F.obj (le_top : U ≤ ⊤) s = 0 := h.trans (map_zero _)
  have k := sec_res f a (le_top : U ≤ ⊤) s
  rw [h',map_zero] at k
  apply hy
  refine (TopCat.Presheaf.germ_ext G.obj (pre f U) (show y ∈ pre f U from hx)
    (homOfLE le_top) (homOfLE le_top) ?_).trans (map_zero (TopCat.Presheaf.germ G.obj ⊤ y trivial).hom)
  rw [map_zero]
  exact k.symm

end ANNS.ChapterII.SheafModules.AbelianSupports
