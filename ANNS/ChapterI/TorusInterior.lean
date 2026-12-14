module

public import ANNS.ChapterI.TorusRegularDescent
public import Mathlib.Topology.Homotopy.Equiv

/-! # I.8.11. The regular interior by a concrete homotopy inverse -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.TorusHeight

open Real CircleHeight
open scoped unitInterval ContDiff

open ContinuousMap

def levelInclusion (c : ℝ) : C(openLevel c,closedLevel c) :=
  ⟨fun x ↦ ⟨x.val,x.property.1,x.property.2.le⟩,continuous_subtypeVal.subtype_mk _⟩

def pushLevel (c : ℝ) (hc : regularHeight c) : C(closedLevel c,openLevel c) :=
  ⟨fun x ↦ ⟨(push (1,⟨x.val,x.property.1⟩)).val,
      (push (1,⟨x.val,x.property.1⟩)).property,push_into hc ⟨x.val,x.property.1⟩ x.property.2⟩,
    (continuous_subtypeVal.comp (continuous_push.comp
      (continuous_const.prodMk (continuous_subtypeVal.subtype_mk _)))).subtype_mk _⟩

def closedMotion (c : ℝ) (hc : regularHeight c) :
    (ContinuousMap.id (closedLevel c)).Homotopy ((levelInclusion c).comp (pushLevel c hc)) where
  toFun p := ⟨(push (p.1,⟨p.2.val,p.2.property.1⟩)).val,
    (push (p.1,⟨p.2.val,p.2.property.1⟩)).property,
    (push_mono p.1 ⟨p.2.val,p.2.property.1⟩).trans p.2.property.2⟩
  continuous_toFun := (continuous_subtypeVal.comp (continuous_push.comp
    (continuous_fst.prodMk ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)))).subtype_mk _
  map_zero_left x := Subtype.ext (congrArg (fun y : torus ↦ y.val) (push_zero ⟨x.val,x.property.1⟩))
  map_one_left _ := rfl

def openMotion (c : ℝ) (hc : regularHeight c) :
    (ContinuousMap.id (openLevel c)).Homotopy ((pushLevel c hc).comp (levelInclusion c)) where
  toFun p := ⟨(push (p.1,⟨p.2.val,p.2.property.1⟩)).val,
    (push (p.1,⟨p.2.val,p.2.property.1⟩)).property,
    (push_mono p.1 ⟨p.2.val,p.2.property.1⟩).trans_lt p.2.property.2⟩
  continuous_toFun := (continuous_subtypeVal.comp (continuous_push.comp
    (continuous_fst.prodMk ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)))).subtype_mk _
  map_zero_left x := Subtype.ext (congrArg (fun y : torus ↦ y.val) (push_zero ⟨x.val,x.property.1⟩))
  map_one_left _ := rfl

/-- Appendix p. 849. The actual inclusion of the strict sublevel in the closed
sublevel is a homotopy equivalence for each regular value, including the tails. -/
def regularInterior (c : ℝ) (hc : regularHeight c) :
    ContinuousMap.HomotopyEquiv (openLevel c) (closedLevel c) :=
  ⟨levelInclusion c,pushLevel c hc,
    ContinuousMap.Homotopic.symm ⟨openMotion c hc⟩,
    ContinuousMap.Homotopic.symm ⟨closedMotion c hc⟩⟩

end ANNS.TorusHeight
