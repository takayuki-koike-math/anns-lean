module

public import ANNSUedaBridge.FlatClassGerm
public import ANNS.ChapterII.CechBaseConstant
public import ANNS.ChapterII.FramePullbackPicard

/-! # ANNS IV.6.4–5. Compatibility with Čech pullback and change of the underlying topological model. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.AlgebraicTopology ANNS.LineClass ANNS.CousinData ANNS.CousinData.Flat
open Potentials FlatLines OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterII.Transition FlatClass FlatClass.Extension
open scoped Classical
namespace ComparisonLine
attribute [local instance] has_ext
variable {R T : LocRingSpC} {X : TopCat.{0}} {Z : Set X}
set_option maxHeartbeats 440000
set_option maxRecDepth 5500
variable {Y : TopCat.{0}}

theorem pull_constant (f : Y ⟶ X) (a : Phase X) :
    action (X:=X) (Y:=Y) Circle f.hom a =
      BaseMap.pullGlobal f (BaseMap.constant f (Additive Circle)) 1 a := by
  obtain ⟨ι,c,hc,rfl⟩ := cech_surjective a
  rw [action_cech (Y:=Y) c hc f.hom,cech,cech,BaseMap.pullGlobal_leg,BaseMap.cl_onC]
  rfl

def via (e : Y ≃ₜ X) : Phase X ≃ Phase Y where
  toFun := action (X:=X) (Y:=Y) Circle ⟨e,e.continuous⟩
  invFun := action (X:=Y) (Y:=X) Circle ⟨e.symm,e.symm.continuous⟩
  left_inv a := by
    rw [action_comp (X:=X) (Y:=Y) (T:=X)]
    have eq : (⟨e,e.continuous⟩ : C(Y,X)).comp ⟨e.symm,e.symm.continuous⟩ = ContinuousMap.id X :=
      ContinuousMap.ext e.apply_symm_apply
    rw [eq,action_id]
  right_inv b := by
    rw [action_comp (X:=Y) (Y:=X) (T:=Y)]
    have eq : (⟨e.symm,e.symm.continuous⟩ : C(X,Y)).comp ⟨e,e.continuous⟩ = ContinuousMap.id Y :=
      ContinuousMap.ext e.symm_apply_apply
    rw [eq,action_id]

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
