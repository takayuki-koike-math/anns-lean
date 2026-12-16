module

public import ANNS.ChapterII.DirectFineComparison
public import ANNS.ChapterII.DirectFineIso

/-! # ANNS II.3.102. Recovering global fineness from restriction to the top open -/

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

variable {X : RingedSpace.{u}} (W : Opens X)

abbrev into := X.ofRestrict (isOpen_inc W)

abbrev returnMap (U : Opens X) : (ambient W).obj ((Opens.map (inc W)).obj U) ⟶ U :=
  (isOpen_inc W).isOpenMap.adjunction.counit.app U

def toDirectOpen (A : Mod X) : A ⟶ (direct (into W)).obj ((onOpen W).obj A) where
  val := {
    app := fun U ↦ A.val.map (returnMap W U.unop).op
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      ext z
      let j := (ambient W).map ((Opens.map (inc W)).map i.unop)
      have e : i ≫ (returnMap W V.unop).op = (returnMap W U.unop).op ≫ j.op :=
        Subsingleton.elim _ _
      exact ConcreteCategory.congr_hom
        ((A.val.presheaf.map_comp i (returnMap W V.unop).op).symm.trans
          ((congrArg A.val.presheaf.map e).trans
            (A.val.presheaf.map_comp (returnMap W U.unop).op j.op))) z }

theorem returnMap_top (U : Opens X) : IsIso (returnMap ⊤ U) := by
  let j : U ⟶ (ambient (⊤ : Opens X)).obj ((Opens.map (inc (⊤ : Opens X))).obj U) :=
    homOfLE fun x hx ↦ ⟨⟨x,trivial⟩,hx,rfl⟩
  exact ⟨j, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

instance toDirectTop_iso (A : Mod X) : IsIso (toDirectOpen ⊤ A) := by
  let G := SheafOfModules.toSheaf (ring X) ⋙ sheafToPresheaf _ AddCommGrpCat.{u}
  have : IsIso (G.map (toDirectOpen ⊤ A)) := by
    apply +allowSynthFailures NatIso.isIso_of_isIso_app
    intro U
    change IsIso (A.val.presheaf.map (returnMap ⊤ U.unop).op)
    let := returnMap_top U.unop
    infer_instance
  exact isIso_of_reflects_iso (toDirectOpen ⊤ A) G

theorem closed_into_top : IsClosedMap (into (⊤ : Opens X)).hom.base := by
  let j : X → (⊤ : Opens X) := fun x ↦ ⟨x,trivial⟩
  have hc : Continuous j := continuous_id.subtype_mk _
  intro Z hz
  have eq : (into (⊤ : Opens X)).hom.base '' Z = j ⁻¹' Z := by
    ext x
    constructor
    · rintro ⟨_,h,rfl⟩
      exact h
    · exact fun h ↦ ⟨j x,h,rfl⟩
  rw [eq]
  exact hz.preimage hc

theorem fine_of_top {A : Mod X} (ha : fineOn ⊤ A) : IsFine (ring X) A :=
  fine_of_iso (asIso (toDirectOpen ⊤ A)) (direct_fine _ closed_into_top ha)

end ANNS.ChapterII.Ringed.Modules
