/-
Adapted from AxiomMath/Stacks, commit 0fda22615cc667db43a1f335ab21abba659c976e,
StacksFrontier/Topology/Sheaves/Modules/Colimits.lean.
Upstream code is licensed under Apache-2.0; see ThirdPartyLicenses/mathlib-Apache-2.0.txt.
Modified for ANNS on 2026-12-08: extracted the required declarations, changed
namespace/imports, and removed Stacks registration attributes. The dependency
remains the ANNS pinned mathlib, not the upstream Stacks package.
-/
module

public import ANNS.ChapterII.SheafModuleColimits
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Topology.Sheaves.Skyscraper

/-! # II.3.58: actual stalk modules and preservation of colimits -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
universe u
namespace ANNS.ChapterII.SheafModules

variable {X : TopCat.{u}}
  (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (x : X)

/-- The stalk of a sheaf of `O`-modules at `x`, regarded as a module over the
stalk `O_x`. -/
noncomputable def stalkObj (M : _root_.SheafOfModules.{u} O) :
    ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x) :=
  ModuleCat.of (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x)
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X) M.val.presheaf x)

/-- Germ-semilinearity of the scalar action on a stalk, with the germ maps written as
bundled morphisms of abelian groups and of rings. -/
theorem germ_hom_smul (M : PresheafOfModules.{u} O.obj) (U : Opens X) (hx : x ∈ U)
    (r : O.obj.obj (op U)) (m : M.obj (op U)) :
    (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X) M.presheaf U x hx).hom (r • m) =
      (TopCat.Presheaf.germ (C := RingCat.{u}) (X := X) O.obj U x hx).hom r •
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X) M.presheaf U x hx).hom m :=
  PresheafOfModules.germ_ringCat_smul M x U hx r m

/-- The linear map on stalks induced by a morphism of sheaves of modules. -/
noncomputable def stalkMap {M N : _root_.SheafOfModules.{u} O} (f : M ⟶ N) :
    stalkObj O x M ⟶ stalkObj O x N :=
  ModuleCat.ofHom
    { toFun := fun s => (ConcreteCategory.hom
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          ((PresheafOfModules.toPresheaf O.obj).map f.val))) s
      map_add' := by intro a b; exact map_add _ _ _
      map_smul' := by
        intro r s
        simp only [RingHom.id_apply]
        obtain ⟨Ur, hxr, a, ha⟩ := TopCat.Presheaf.exists_germ_eq O.obj r
        obtain ⟨Um, hxm, m, hm⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf s
        let U : Opens X := Ur ⊓ Um
        have hxU : x ∈ U := ⟨hxr, hxm⟩
        let iUr : U ⟶ Ur := homOfLE inf_le_left
        let iUm : U ⟶ Um := homOfLE inf_le_right
        let a' : O.obj.obj (op U) := (O.obj.map iUr.op).hom a
        let m' : M.val.obj (op U) := (M.val.presheaf.map iUm.op).hom m
        have hga : (TopCat.Presheaf.germ (C := RingCat.{u}) (X := X)
            O.obj U x hxU).hom a' = r := by
          rw [show a' = (O.obj.map iUr.op).hom a from rfl,
            TopCat.Presheaf.germ_res_apply]
          exact ha
        have hgm : (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
            M.val.presheaf U x hxU).hom m' = s := by
          rw [show m' = (M.val.presheaf.map iUm.op).hom m from rfl,
            TopCat.Presheaf.germ_res_apply]
          exact hm
        let Φ := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          ((PresheafOfModules.toPresheaf O.obj).map f.val)
        have eM : r • s = (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
            M.val.presheaf U x hxU).hom (a' • m') := by
          rw [← hga, ← hgm]
          exact (germ_hom_smul O x M.val U hxU a' m').symm
        have nat : ∀ t : M.val.obj (op U),
            Φ.hom ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
              M.val.presheaf U x hxU).hom t) =
              (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
                N.val.presheaf U x hxU).hom (f.val.app (op U) t) := by
          intro t
          exact TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
            ((PresheafOfModules.toPresheaf O.obj).map f.val) t
        have lin : f.val.app (op U) (a' • m') = a' • f.val.app (op U) m' :=
          map_smul _ _ _
        have eN := germ_hom_smul O x N.val U hxU a' (f.val.app (op U) m')
        rw [eM, nat, lin, eN, hga, ← nat, hgm] }

/-- Taking the stalk at `x` as a module over the stalk of the sheaf of rings. -/
noncomputable def stalkFunctor :
    CategoryTheory.Functor (_root_.SheafOfModules.{u} O)
      (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x)) where
  obj := stalkObj O x
  map := stalkMap O x
  map_id M := by
    ext s
    change ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf O.obj).map (𝟙 M.val))).hom s = s
    simp
    rfl
  map_comp f g := by
    ext s
    change ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf O.obj).map (f.val ≫ g.val))).hom s = _
    simp [stalkMap]
    rfl

/-- The canonical map from the colimit of the stalks of a diagram of sheaves
of modules to the stalk of its colimit is an isomorphism. It is the inverse of
`CategoryTheory.Limits.preservesColimitIso`; its compatibility with the colimit
inclusions is `CategoryTheory.Limits.ι_preservesColimitIso_inv`. -/
@[instance]
lemma stalkFunctor_preservesColimits : PreservesColimits (stalkFunctor O x) := by
  let G := forget₂ (ModuleCat.{u} (TopCat.Presheaf.stalk
    (C := RingCat.{u}) (X := X) O.obj x)) AddCommGrpCat.{u}
  have h : PreservesColimits (stalkFunctor O x ⋙ G) := by
    change PreservesColimits ((_root_.SheafOfModules.toSheaf O ⋙
      TopCat.Sheaf.forget AddCommGrpCat.{u} X) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)
    have hM : PreservesColimits (_root_.SheafOfModules.toSheaf.{u, u, u, u} O) :=
      toSheaf_preservesColimits O
    have hs' : PreservesColimitsOfSize.{u, u, u, u, u + 1, u + 1}
        (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) := by infer_instance
    change PreservesColimits (_root_.SheafOfModules.toSheaf O ⋙
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x))
    exact @comp_preservesColimits.{u, u, u, u, u, u + 1, u + 1, u + 1}
      _ _ _ _ _ _ (_root_.SheafOfModules.toSheaf O)
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) hM hs'
  have hr : ReflectsColimits G := ⟨fun {J} _ => inferInstance⟩
  exact preservesColimits_of_reflects_of_preserves (stalkFunctor O x) G

end ANNS.ChapterII.SheafModules

