module

public import ANNS.ChapterII.IntrinsicRestriction

/-! # ANNS II.3.74. The support in an open subspace is the same set in the ambient space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.CompactMV.Intrinsic

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X)

theorem ambient_top : (ambient W).obj ⊤ = W := by
  ext x
  constructor
  · rintro ⟨y,_,rfl⟩
    exact y.property
  · exact fun hx ↦ ⟨⟨x,hx⟩,trivial,rfl⟩

theorem zero_iff {U : Opens X} (F : SheafOfModules.{u} R) (s : Sec R F U) (x : X)
    (hx : x ∈ U) :
    family R F s x = 0 ↔ ∃ (V : Opens X) (_ : x ∈ V) (i : V ≤ U), MayerVietoris.res R F i s = 0 := by
  rw [family_eq R F s x hx]
  have hz : germAt R F (0 : Sec R F U) x hx = 0 :=
    map_zero (TopCat.Presheaf.germ F.val.presheaf U x hx).hom
  constructor
  · intro h
    obtain ⟨V,hv,i,j,e⟩ := TopCat.Presheaf.germ_eq F.val.presheaf x hx hx s 0
      (h.trans hz.symm)
    exact ⟨V,hv,i.le,e.trans (map_zero (F.val.map j.op).hom)⟩
  · rintro ⟨V,hv,i,e⟩
    change F.val.map (homOfLE i).op s = 0 at e
    rw [← germ_res R F (homOfLE i) s x hv,e]
    exact map_zero (TopCat.Presheaf.germ F.val.presheaf V x hv).hom

variable (F : SheafOfModules.{u} R)

theorem zero_on_open {U : Opens W}
    (s : Sec (X := TopCat.of W) (onRing R W) ((onOpen R W).obj F) U) (x : W) (hx : x ∈ U) :
    family (X := TopCat.of W) (onRing R W) ((onOpen R W).obj F) s x = 0 ↔
      family R F (U := (ambient W).obj U) s (inc W x) = 0 := by
  rw [zero_iff (X := TopCat.of W) _ _ _ _ hx,zero_iff R (U := (ambient W).obj U) F s (inc W x) ⟨x,hx,rfl⟩]
  constructor
  · rintro ⟨V,hv,i,h⟩
    exact ⟨(ambient W).obj V,⟨x,hv,rfl⟩,((ambient W).map (homOfLE i)).le,h⟩
  · rintro ⟨D,hd,i,h⟩
    obtain ⟨V,hv,rfl⟩ := ambient_subopen W i
    obtain ⟨y,hy,he⟩ := hd
    have ex : y = x := Subtype.ext he
    exact ⟨V,ex ▸ hy,hv,h⟩

theorem support_image (s : Sec (X := TopCat.of W) (onRing R W) ((onOpen R W).obj F) ⊤) :
    (inc W) '' (supp (X := TopCat.of W) (onRing R W) (F := (onOpen R W).obj F) s) =
      localSupport R F (U := (ambient W).obj ⊤) s := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact fun h ↦ hy ((zero_on_open R W F s y trivial).mpr h)
  · intro h
    obtain ⟨y,hy,rfl⟩ := localSupport_subset R F _ h
    exact ⟨y,fun k ↦ h ((zero_on_open R W F s y hy).mp k),rfl⟩

theorem compact_iff (s : Sec (X := TopCat.of W) (onRing R W) ((onOpen R W).obj F) ⊤) :
    IsCompact (supp (X := TopCat.of W) (onRing R W) (F := (onOpen R W).obj F) s) ↔
      IsCompact (localSupport R F (U := (ambient W).obj ⊤) s) := by
  rw [← support_image R W F s]
  exact (isOpen_inc W).isEmbedding.isCompact_iff

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
