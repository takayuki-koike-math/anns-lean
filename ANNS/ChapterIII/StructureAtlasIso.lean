module

public import ANNS.ChapterIII.PatchDescent

/-! # ANNS III.2.1. Recovery over the identity, by evaluation in residue fields -/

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

namespace Reconstruction

variable (a : ∀ p : R.space, Patch R p)

def realize : R.space.presheaf ⟶ (induced a).functions.presheaf where
  app W := CommRingCat.ofHom (asFunction a W.unop)
  naturality U V i := by
    ext s
    apply Subtype.ext
    funext z
    exact value_res i.unop.le s z

instance : IsIso (realize a) := by
  have : ∀ W, IsIso ((realize a).app W) := fun W ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr (asFunction_bijective a W.unop)
  exact NatIso.isIso_of_isIso_app _

def iso : (induced a).object ≅ R := by
  let e : (induced a).functions.lrs ≅ R.space :=
    LocallyRingedSpace.isoOfSheafedSpaceIso
      (SheafedSpace.fullyFaithfulForgetToPresheafedSpace.preimageIso
        (PresheafedSpace.isoOfComponents (Iso.refl R.space.toTopCat) (asIso (realize a)).symm))
  apply isoOfCompatible e
  intro z
  change asFunction a ⊤ (R.scalar z) = (induced a).functions.scalar z
  apply Subtype.ext
  funext v
  exact (congrArg (R.value v) (constants_top R.space R.scalar z).symm).trans (R.value_const v z)

theorem iso_base : (iso a).hom.val.base = 𝟙 R.space.toTopCat := rfl

theorem iso_base_inv : (iso a).inv.val.base = 𝟙 R.space.toTopCat := rfl

theorem iso_apply (W : Opens R.space) (s : Sections R.space W) (z : W) :
    (show (induced a).Ring W from (iso a).hom.val.c.app (op W) s).val z = R.value z s :=
  rfl

end Reconstruction

theorem Modeled.ofIso (h : Modeled R) (e : R ≅ S) : Modeled S := by
  intro y
  let p := e.inv.val.base y
  let a := h.patches p
  let b : Patch S y :=
    { dim := a.dim
      V := a.V
      i := a.i ≫ e.hom
      immersion := by
        change LocallyRingedSpace.IsOpenImmersion (a.i.val ≫ (LocRingSpC.forget.mapIso e).hom)
        infer_instance
      center := a.center
      atCenter := (congrArg e.hom.val.base a.atCenter).trans
        (congrArg (fun k : S ⟶ S ↦ k.val.base y) e.inv_hom_id) }
  exact ⟨b.dim,b.modeledAt b.center_mem⟩

theorem chart_characterization (R : LocRingSpC) :
    Modeled R ↔ ∃ A : Atlas R.space, ∃ e : A.object ≅ R,
      e.hom.val.base = 𝟙 R.space.toTopCat :=
  ⟨fun h ↦ ⟨induced h.patches,Reconstruction.iso h.patches,rfl⟩,
   fun ⟨A,e,_⟩ ↦ A.modeled.ofIso e⟩

theorem manifold_characterization (R : LocRingSpC) :
    IsComplexManifold R ↔ T2Space R.space ∧ SecondCountableTopology R.space ∧
      ∃ A : Atlas R.space, ∃ e : A.object ≅ R, e.hom.val.base = 𝟙 R.space.toTopCat :=
  ⟨fun h ↦ ⟨h.hausdorff,h.countable,(chart_characterization R).mp h.chart⟩,
    fun h ↦ ⟨h.1,h.2.1,(chart_characterization R).mpr h.2.2⟩⟩

end ANNS.ChapterIII.ComplexGeometry
