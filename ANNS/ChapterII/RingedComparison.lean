module

public import ANNS.ChapterII.RingedExtensionAdjunction

/-! # II.3.107. Exactness of pullback by a flat morphism of ringed spaces

The inverse image is built using filtered colimits and sheafification. The
module pullback is identified with extension of scalars by uniqueness of left
adjoints. Thus no comparison isomorphisms are required as hypotheses. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Modules
open SheafOfModules
universe u

variable {X : RingedSpace.{u}}
variable {Y : RingedSpace.{u}} (f : X ⟶ Y)

namespace Inverse
variable (M : Mod Y) {T D : (Opens X)ᵒᵖ} {V W : (Opens Y)ᵒᵖ}

def compositeHom (N : Mod X) :
    (((image f ⋙ Extension.extend f).obj M) ⟶ N) ≃ (M ⟶ (direct f).obj N) :=
  (Extension.extHom f ((image f).obj M) N).trans (imageHom f M N)

variable {M} {M' : Mod Y} {N N' : Mod X}

theorem composite_left (a : M' ⟶ M) (b : (image f ⋙ Extension.extend f).obj M ⟶ N) :
    compositeHom f M' N ((image f ⋙ Extension.extend f).map a ≫ b) =
      a ≫ compositeHom f M N b := by
  unfold compositeHom
  erw [Equiv.trans_apply,Equiv.trans_apply,Functor.comp_map,Extension.extHom_left f ((image f).map a) b,imageHom_left]
  rfl

theorem composite_right (a : (image f ⋙ Extension.extend f).obj M ⟶ N) (b : N ⟶ N') :
    compositeHom f M N' (a ≫ b) = compositeHom f M N a ≫ (direct f).map b := by
  unfold compositeHom
  erw [Equiv.trans_apply,Equiv.trans_apply,Extension.extHom_right f (M := (image f).obj M) a b,imageHom_right]
  rfl

def adjunction : image f ⋙ Extension.extend f ⊣ direct f :=
  Adjunction.mkOfHomEquiv {
    homEquiv := compositeHom f
    homEquiv_naturality_left_symm := by
      intro M' M N a b
      apply (compositeHom f M' N).injective
      rw [composite_left,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    homEquiv_naturality_right := fun a b ↦ composite_right f a b }

def comparison : image f ⋙ Extension.extend f ≅ inverse f :=
  Adjunction.leftAdjointUniq (adjunction f) (proposition_3_99_ii f)

def canonical : InverseComparison f where
  image := image f
  imageIso := imageIso f
  tensorIso := Functor.isoWhiskerLeft (image f) (Extension.asTensor f) ≪≫
    Functor.isoWhiskerRight (comparison f) (ab X)

end Inverse

theorem proposition_3_107_flat (h : Flat (asModule f)) : ExactFunctor (inverse f) :=
  proposition_3_107 f (Inverse.canonical f) h

end Modules
end ANNS.ChapterII.Ringed
