module

public import ANNS.ChapterIII.SteinFactorization
public import ANNS.ChapterIII.ProperDirectImage

/-! # ANNS v1.2, p. 510. The coherent algebra in the Stein factorization

The ring and module isomorphisms are induced by the same maps on sections.
All pushforwards and structure maps refer to the original ringed spaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1470000
set_option synthInstance.maxHeartbeats 210000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Coherence ThickModel

variable {X Y S : LocRingSpC} {f : X ⟶ S} {π : X ⟶ Y} {ν : Y ⟶ S}

abbrev rings (f : X ⟶ S) :=
  (TopCat.Sheaf.pushforward CommRingCat f.val.base).obj X.space.sheaf

abbrev functions (f : X ⟶ S) :=
  (Modules.direct (ringed f)).obj (SheafOfModules.unit (structureSheaf X))

namespace IsFactorization

variable (h : IsFactorization f π ν)
include h

/-- Push the given natural isomorphism to the base. -/
def algebraIso : rings ν ≅ rings f := by
  obtain ⟨_, rfl, _, _, _, _, hi⟩ := h
  exact (TopCat.Sheaf.pushforward CommRingCat ν.val.base).mapIso (asIso (structureMap π))

theorem algebraIso_over :
    structureMap ν ≫ h.algebraIso.hom = structureMap f := by
  obtain ⟨_, rfl, _, _, _, _, _⟩ := h
  rfl

theorem algebraIso_app (U : Opens S.space) (a : (rings ν).obj.obj (op U)) :
    h.algebraIso.hom.hom.app (op U) a =
      (eqToHom (congrArg (fun t : X ⟶ S => (rings t).obj.obj (op U)) h.factor))
        (π.val.c.app (op ((Opens.map ν.val.base).obj U)) a) := by
  obtain ⟨_, rfl, _, _, _, _, _⟩ := h
  rfl

end IsFactorization

/-- Restriction of scalars along the two structure maps. -/
def linearMap (u : rings ν ⟶ rings f) (hu : structureMap ν ≫ u = structureMap f) :
    functions ν ⟶ functions f where
  val := {
    app := fun U ↦ ModuleCat.homEquiv.symm {
      toFun := fun a ↦ u.hom.app U a
      map_add' := fun a b ↦ map_add (u.hom.app U).hom a b
      map_smul' := by
        intro r a
        have hr : u.hom.app U ((structureMap ν).hom.app U r) =
            (structureMap f).hom.app U r := by
          exact congrArg (fun m : S.space.sheaf ⟶ rings f ↦ m.hom.app U r) hu
        change (u.hom.app U).hom ((structureMap ν).hom.app U r * (show (rings ν).obj.obj U from a)) =
          (structureMap f).hom.app U r * u.hom.app U a
        exact (map_mul (u.hom.app U).hom _ _).trans (congrArg (· * u.hom.app U a) hr)
    }
    naturality := by
      intro U V i
      ext a
      exact u.hom.naturality_apply i a
  }

theorem linearMap_comp {Z : LocRingSpC} {g : Z ⟶ S}
    (u : rings ν ⟶ rings f) (v : rings f ⟶ rings g)
    (hu : structureMap ν ≫ u = structureMap f) (hv : structureMap f ≫ v = structureMap g) :
    linearMap u hu ≫ linearMap v hv =
      linearMap (u ≫ v) (by rw [← Category.assoc, hu, hv]) := by
  rfl

theorem linearMap_id : linearMap (𝟙 (rings f)) (Category.comp_id (structureMap f)) =
    𝟙 (functions f) := by
  rfl

theorem linearMap_cancel (u : rings ν ⟶ rings f) (v : rings f ⟶ rings ν)
    (hu : structureMap ν ≫ u = structureMap f) (hv : structureMap f ≫ v = structureMap ν)
    (huv : u ≫ v = 𝟙 _) : linearMap u hu ≫ linearMap v hv = 𝟙 _ := by
  rw [linearMap_comp]
  generalize_proofs h
  revert h
  rw [huv]
  exact fun _ ↦ linearMap_id

namespace IsFactorization

variable (h : IsFactorization f π ν)
include h

theorem algebraIso_inv_over : structureMap f ≫ h.algebraIso.inv = structureMap ν := by
  rw [← h.algebraIso_over, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The same isomorphism for the ANNS direct image functor of II.3.99. -/
def moduleIso : functions ν ≅ functions f where
  hom := linearMap _ h.algebraIso_over
  inv := linearMap _ h.algebraIso_inv_over
  hom_inv_id := linearMap_cancel _ _ _ _ h.algebraIso.hom_inv_id
  inv_hom_id := linearMap_cancel _ _ _ _ h.algebraIso.inv_hom_id

theorem moduleIso_app (U : Opens S.space) (a : (rings ν).obj.obj (op U)) :
    (h.moduleIso.hom.val.app (op U)) a = h.algebraIso.hom.hom.app (op U) a := rfl

end IsFactorization

theorem coherent (x : IsComplexSpace X) (s : IsComplexSpace S)
    (p : IsProperMap f.val.base) : Coherent (functions f) :=
  coherent_direct f x s p x.coherent

/-- The finite factor realizes the coherent algebra, including its
multiplication. The isomorphism is induced by the given projection π. -/
theorem factorization_with_algebra (x : IsComplexSpace X) (s : IsComplexSpace S)
    (f : X ⟶ S) (p : IsProperMap f.val.base) :
    Coherent (functions f) ∧
    ∃ (Y : LocRingSpC) (π : X ⟶ Y) (ν : Y ⟶ S), IsFactorization f π ν ∧
      Coherent (functions ν) ∧
      ∃ (e : rings ν ≅ rings f) (l : functions ν ≅ functions f),
        structureMap ν ≫ e.hom = structureMap f ∧
        ∀ (U : Opens S.space) (a : (rings ν).obj.obj (op U)),
          l.hom.val.app (op U) a = e.hom.hom.app (op U) a := by
  obtain ⟨Y, π, ν, h⟩ := factorization x s f p
  have hc := coherent x s p
  exact ⟨hc, Y, π, ν, h, hc.of_iso h.moduleIso.symm, h.algebraIso, h.moduleIso,
    h.algebraIso_over, h.moduleIso_app⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization
