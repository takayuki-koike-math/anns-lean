module

public import ANNS.ChapterII.CechBaseConstant
public import ANNS.ChapterII.ContinuousAtlasFlat
public import ANNS.ChapterI.CousinPullback

/-! # ANNS II.3.86–88. Pullback of actual transition data, Čech cocycles, and the group of topological line bundles. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.ContinuousAtlas

open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence
attribute [local instance] OrderedCech.has_ext
variable {X Y Z : TopCat.{0}} {ι : Type} (f : Y ⟶ X)
    {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]


def continuousMap (P : Type) [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P] :
    (continuousValues X P).sheaf ⟶ (BaseMap.push f).obj (continuousValues Y P).sheaf where
  hom := {
    app := fun W ↦ AddCommGrpCat.ofHom {
      toFun := fun s ↦ ⟨s.val ∘ BaseMap.onOpen f W.unop,
        (show Continuous s.val from s.property).comp (BaseMap.onOpen f W.unop).continuous⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    naturality := by intro W D i; rfl }

theorem pull_cech (c : Cocycle ι X G) :
    BaseMap.pullGlobal f (continuousMap f (Additive G)) 1 (cech c) = cech (c.pullback f.hom) := by
  rw [cech,BaseMap.pullGlobal_leg,BaseMap.cl_onC]
  rfl

omit [IsTopologicalGroup G] in
theorem pull_flat (c : Cocycle ι X G) (hc : c.IsFlat) :
    SingularEdge.globalPull f (Additive G) 1 (Transition.FlatClass.cech c hc) =
      Transition.FlatClass.cech (c.pullback f.hom) (c.pullback_isFlat f.hom hc) := by
  rw [← BaseMap.pullGlobal_constant,Transition.FlatClass.cech,BaseMap.pullGlobal_leg,BaseMap.cl_onC]
  rfl

def pullLines : LineClass.Lines X →+ LineClass.Lines Y :=
  (lineAddEquiv Y).symm.toAddMonoidHom.comp
    ((BaseMap.pullGlobal f (continuousMap f (Additive ℂˣ)) 1).hom.comp
      (lineAddEquiv X).toAddMonoidHom)

def pullBundle (P : Presentation X ℂˣ ℂ) : Presentation Y ℂˣ ℂ :=
  (Datum.mk P.Index (P.atlas.cocycle.pullback f.hom)).bundle ℂ

theorem pullLines_apply (P : Presentation X ℂˣ ℂ) :
    pullLines f (bundleClass P) = bundleClass (pullBundle f P) := by
  apply (lineAddEquiv Y).injective
  exact ((lineAddEquiv Y).apply_symm_apply _).trans (pull_cech f P.atlas.cocycle)

theorem pullLines_id (L : LineClass.Lines X) : pullLines (𝟙 X) L = L := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep L
  apply (lineAddEquiv X).injective
  rw [show (Quotient.mk _ P) = bundleClass P from rfl,pullLines_apply]
  rfl

theorem pullLines_comp (g : Z ⟶ Y) (L : LineClass.Lines X) :
    pullLines (g ≫ f) L = pullLines g (pullLines f L) := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep L
  change pullLines _ (bundleClass P) = pullLines _ (pullLines _ (bundleClass P))
  rw [pullLines_apply,pullLines_apply,pullLines_apply]
  rfl

end ANNS.ChapterII.ContinuousAtlas
