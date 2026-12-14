module

public import ANNS.ChapterI.MVCover

/-! # Naturality of the simplicial augmentation and injectivity on H₀
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial Classical
universe u v w

namespace ANNS.MayerVietoris

variable {C : Type v} [Category.{w} C] [Abelian C] [HasCoproducts.{u} C] (R : C)

def vertex (X : SSet.{u}) (x : X _⦋0⦌) : R ⟶ (X.chainComplex R).homology 0 :=
  (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
    (X.chainComplex R).homologyπ 0

theorem vertex_augmentation (X : SSet.{u}) (x : X _⦋0⦌) :
    vertex R X x ≫ X.homology₀ε R = 𝟙 _ := by simp [vertex]

theorem vertex_natural {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    vertex R X x ≫ homologyMap (SSet.chainComplexMap f R) 0 =
      vertex R Y (f.app _ x) := by
  rw [vertex,Category.assoc,homologyπ_naturality,← Category.assoc,
    liftCycles_comp_cyclesMap]
  simp [vertex,SSet.ι_chainComplexMap_f]

theorem augmentation_natural {X Y : SSet.{u}} (f : X ⟶ Y) :
    homologyMap (SSet.chainComplexMap f R) 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  let K := X.chainComplex R
  have := ChainComplex.isIso_iCycles₀ K
  apply (cancel_epi (K.homologyπ 0)).mp
  apply (cancel_epi (inv (K.iCycles 0))).mp
  apply SSet.chainComplex_hom_ext
  intro x
  have he : X.ιChainComplex x ≫ inv (K.iCycles 0) =
      K.liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) := by
    apply (cancel_mono (K.iCycles 0)).mp
    simp
  rw [← Category.assoc,← Category.assoc (X.ιChainComplex x),he,← Category.assoc,
    ← Category.assoc _ (K.homologyπ 0)]
  change vertex R X x ≫ _ ≫ _ = vertex R X x ≫ _
  rw [← Category.assoc,vertex_natural,vertex_augmentation,vertex_augmentation]

end ANNS.MayerVietoris
