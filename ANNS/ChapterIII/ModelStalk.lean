module

public import ANNS.ChapterIII.ManifoldCoherence
public import ANNS.ChapterIII.StalkAlgebra

/-! # ANNS III.2.5. Comparing the CommRingCat stalk with the stalk of the Oka model -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open LocRingSpC Atlas

variable {R S : LocRingSpC} {x y : R.space}

open Coherence

abbrev LocalRing (R : LocRingSpC) (x : R.space) := ↥(R.space.presheaf.stalk x)

def forgetStalk (R : LocRingSpC) (x : R.space) :
    LocalRing R x ≃+* ringAt (structureSheaf R) x :=
  (preservesColimitIso (forget₂ CommRingCat RingCat.{0})
    ((OpenNhds.inclusion x).op ⋙ R.space.presheaf)).ringCatIsoToRingEquiv

theorem forgetStalk_germ {W : Opens R.space} (hx : x ∈ W) (s : Sections R.space W) :
    forgetStalk R x (R.space.presheaf.germ W x hx s) = germR (structureSheaf R) hx s :=
  ConcreteCategory.congr_hom (ι_preservesColimitIso_hom (forget₂ CommRingCat RingCat.{0})
    ((OpenNhds.inclusion x).op ⋙ R.space.presheaf) (op ⟨W,hx⟩)) s

variable {D : Opens (H n)} {p : D}

def domainStalk (p : D) : HolStalk p ≃+* LocalRing (model D) p :=
  (((TopCat.Presheaf.stalkFunctor RingCat (X := TopCat.of D) p).mapIso
    ((sheafToPresheaf _ _).mapIso (modelIso D))).ringCatIsoToRingEquiv).trans
      (forgetStalk (model D) p).symm

theorem domainStalk_germ {W : Opens D} (hp : p ∈ W) (s : Coeff (holomorphicSheaf D) W) :
    domainStalk p (germR (holomorphicSheaf D) hp s) =
      (model D).space.presheaf.germ W p hp (domainSections D W s) := by
  apply (forgetStalk (model D) p).injective
  rw [forgetStalk_germ,domainStalk,RingEquiv.trans_apply]
  refine ((forgetStalk (model D) p).apply_symm_apply _).trans ?_
  exact TopCat.Presheaf.stalkFunctor_map_germ_apply (X := TopCat.of D) W p hp (modelMap D).hom s

def openStalk (f : R ⟶ S) [LocallyRingedSpace.IsOpenImmersion f.val] (p : R.space) :
    LocalRing S (f.val.base p) ≃+* LocalRing R p := by
  have : IsIso (f.val.stalkMap p) := inferInstanceAs (IsIso (f.val.toHom.stalkMap p))
  exact (asIso (f.val.stalkMap p)).commRingCatIsoToRingEquiv

def Patch.stalk (P : Patch R x) : LocalRing R x ≃+* HolStalk P.center :=
  Eq.mp (congrArg (fun z : R.space ↦ LocalRing R z ≃+* HolStalk P.center) P.atCenter)
    ((openStalk P.i P.center).trans (domainStalk P.center).symm)

end ANNS.ChapterIII.ComplexGeometry
