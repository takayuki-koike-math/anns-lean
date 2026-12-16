module

public import ANNS.ChapterII.RingedReconstructSections

/-! # II.3.97. The reconstructed structure sheaf, canonically over the identity -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


open scoped Manifold ContDiff
open Topology Filter

namespace LocRingSpC
open LocallyRingedSpace.IsOpenImmersion
variable {X Y : LocRingSpC}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


def isoOfCompatible (e : X.space ≅ Y.space) (h : Compatible X Y e.hom) : X ≅ Y where
  hom := ⟨e.hom,h⟩
  inv := ⟨e.inv,fun z ↦
    (congrArg (e.inv.c.app (op ⊤)) (h z).symm).trans
      (congrArg (fun f : Y.space ⟶ Y.space ↦ (show Sections Y.space ⊤ from f.c.app (op ⊤) (Y.scalar z))) e.inv_hom_id)⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

namespace Reconstruction
variable (a : ∀ p : X.space, Patch X E p)

variable [FiniteDimensional ℝ E]

def realization : X.space.presheaf ⟶ (model a).presheaf where
  app U := CommRingCat.ofHom (asFunction a U.unop)
  naturality U V i := by
    ext s
    apply Subtype.ext
    funext x
    exact (asFunction_apply a V.unop _ x).trans
      ((value_res i.unop.le s x).trans (asFunction_apply a U.unop s (i.unop x)).symm)

instance : IsIso (realization a) := by
  have : ∀ U, IsIso ((realization a).app U) := fun U ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr (asFunction_bijective a U.unop)
  exact NatIso.isIso_of_isIso_app _

def realizationIso : (model a).lrs ≅ X.space :=
  LocallyRingedSpace.isoOfSheafedSpaceIso
    (SheafedSpace.fullyFaithfulForgetToPresheafedSpace.preimageIso
      (PresheafedSpace.isoOfComponents (Iso.refl X.space.toTopCat) (asIso (realization a)).symm))

def structureIso : (model a).object ≅ X := by
  apply isoOfCompatible (realizationIso a)
  intro z
  change asFunction a ⊤ (X.scalar z) = (model a).scalar z
  apply Subtype.ext
  funext x
  exact (asFunction_apply a _ _ x).trans
    ((congrArg (X.value x) (constants_top X.space X.scalar z).symm).trans
      (X.value_const x z))

theorem structureIso_base : (structureIso a).hom.val.base = 𝟙 X.space.toTopCat := rfl

theorem structureIso_apply (W : Opens X.space) (s : Sections X.space W) (x : W) :
    (show (model a).ring W from (structureIso a).hom.val.c.app (op W) s).val x =
      X.value x s := asFunction_apply a W s x

end Reconstruction

theorem example_3_97_reconstruction [FiniteDimensional ℝ E] (h : X.LocallyEuclidean E) :
    ∃ _ : ChartedSpace E X.space, IsManifold 𝓘(ℝ,E) ∞ X.space ∧
      ∃ e : (Functions.smooth 𝓘(ℝ,E) X.space.toTopCat).object ≅ X,
        e.hom.val.base = 𝟙 X.space.toTopCat :=
  ⟨Reconstruction.charts h.patches,Reconstruction.manifold h.patches,
    Reconstruction.structureIso h.patches,Reconstruction.structureIso_base h.patches⟩

end LocRingSpC
end ANNS.ChapterII.Ringed
