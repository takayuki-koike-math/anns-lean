module

public import ANNS.ChapterII.SoftAndFine
public import ANNS.ChapterII.ClosedCoverInduction
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # ANNS II.3.63. Arithmetic and morphisms on sections along a subset -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

variable {F G : SheafOfModules.{u} R} {K : Set X} {s t : Family R F}

theorem represent_at (x : X) (a : stalkObj R x F) :
    ∃ r : Family R F, (rule R F).valid x r ∧ r x = a := by
  obtain ⟨U,hx,z,he⟩ := TopCat.Presheaf.exists_germ_eq F.val.presheaf (x := x) a
  exact ⟨family R F (U := U) z,valid_family R F _ x hx,(family_eq R F _ x hx).trans he⟩

def mapFamily (f : F ⟶ G) (s : Family R F) : Family R G :=
  fun x ↦ (stalkMap R x f).hom (s x)

theorem mapFamily_eq (f : F ⟶ G) {U : Opens X} (s : Sec R F U)
    (x : X) (hx : x ∈ U) :
    mapFamily R f (family R F s) x = family R G (f.val.app (op U) s) x := by
  unfold mapFamily
  rw [family_eq R F s x hx, family_eq R G _ x hx]
  exact stalkMap_germ R x f U hx s

theorem map_valid (f : F ⟶ G) {x : X} (hs : (rule R F).valid x s) :
    (rule R G).valid x (mapFamily R f s) := by
  obtain ⟨U,hx,z,h⟩ := hs
  apply (rule R G).congr (valid_family R G (f.val.app (op U) z) x hx)
  filter_upwards [U.isOpen.mem_nhds hx,h] with y hy he
  rw [← mapFamily_eq R f z y hy]
  exact congrArg (stalkMap R y f).hom he

theorem sub_valid {x : X} (hs : (rule R F).valid x s) (ht : (rule R F).valid x t) :
    (rule R F).valid x (s-t) := by
  obtain ⟨U,hx,z,h⟩ := hs
  obtain ⟨V,hy,w,k⟩ := ht
  let W := U ⊓ V
  let a : Sec R F W := F.val.map (U.infLELeft V).op z
  let b : Sec R F W := F.val.map (U.infLERight V).op w
  apply (rule R F).congr (valid_family R F (a-b) x ⟨hx,hy⟩)
  filter_upwards [W.isOpen.mem_nhds (show x ∈ W from ⟨hx,hy⟩),h,k] with y hm he he'
  rw [family_eq R F (a-b) y hm, Pi.sub_apply, ← he, ← he',family_eq R F z y hm.1,
    family_eq R F w y hm.2,← germ_res R F (U.infLELeft V) z y hm,
    ← germ_res R F (U.infLERight V) w y hm]
  exact map_sub (TopCat.Presheaf.germ F.val.presheaf W y hm).hom a b

theorem sub_along (hs : (rule R F).Along K s) (ht : (rule R F).Along K t) :
    (rule R F).Along K (s-t) := by
  intro x hx
  obtain ⟨a,ha,he⟩ := hs x hx
  obtain ⟨b,hb,he'⟩ := ht x hx
  refine ⟨a-b,sub_valid R ha hb,?_⟩
  filter_upwards [he,he'] with y h k hy
  exact congrArg₂ (· - ·) (h hy) (k hy)

theorem along_of_mono (f : F ⟶ G) [Mono f]
    (hs : (rule R G).Along K (mapFamily R f s)) : (rule R F).Along K s := by
  intro x hx
  obtain ⟨a,ha,he⟩ := hs x hx
  obtain ⟨r,hr,h⟩ := represent_at R (F := F) x (s x)
  have eq : mapFamily R f r x = a x :=
    (congrArg (stalkMap R x f).hom h).trans (he.self_of_nhds hx).symm
  refine ⟨r,hr,?_⟩
  filter_upwards [(rule R G).unique (map_valid R f hr) ha eq,he] with y e k hy
  exact (mono_iff_injective_stalkMap f).mp inferInstance y (e.trans (k hy))

end SheafModules

end ANNS.ChapterII
