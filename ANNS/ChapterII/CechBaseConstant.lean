module

public import ANNS.ChapterII.CechBaseFunctor
public import ANNS.ChapterII.SingularEdgeSheaf

/-! # ANNS II.3.79–81. Precomposition of locally constant sections gives the original cochain pullback. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.BaseMap

universe u

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext enough
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens X} {n m : ℕ}
    {F F' : AbSheaf X} {G G' : AbSheaf Y} {B : AbSheaf Z}


open TopologicalComparison
open TopologicalComparison.SingularEdge
variable (f : Y ⟶ X) {P Q : Type u} [AddCommGroup P] [AddCommGroup Q]


def onOpen (W : Opens X) : C(↥(pre f W),↥W) where
  toFun x := ⟨f x.val,x.property⟩
  continuous_toFun := (f.hom.continuous.comp continuous_subtypeVal).subtype_mk _

def constant (P : Type u) [AddCommGroup P] : GX X P ⟶ (push f).obj (GX Y P) where
  hom := {
    app := fun W ↦ AddCommGrpCat.ofHom {
      toFun := fun s ↦ ⟨s.val ∘ onOpen f W.unop,
        IsLocallyConstant.comp_continuous (show IsLocallyConstant s.val from s.property)
          (onOpen f W.unop).continuous⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    naturality := by intro W D i; rfl }

theorem constant_square (φ : P →ₗ[ℤ] Q) :
    coefficient X φ ≫ constant f Q = constant f P ≫ (push f).map (coefficient Y φ) := by
  ext W s
  rfl

theorem constant_cover (hu : iSup U = ⊤) (x : Hc (GX X P) U n) :
    onCoh f (constant f P) U n x = (baseChange f U).onCover hu P n x := by
  obtain ⟨z,hz,rfl⟩ := cl_surj x
  rw [cl_onC,Over.onCover_cl]
  rfl

theorem pullGlobal_constant (x : Global (GX X P) n) :
    pullGlobal f (constant f P) n x = globalPull f P n x := by
  obtain ⟨D,z,rfl⟩ := global_rep _ _ x
  rw [pullGlobal_leg,globalPull_leg (baseChange f D.family) D.total (cover f D.total),
    constant_cover f D.total]
  rfl

end ANNS.ChapterII.OrderedCech.Comparison.BaseMap
