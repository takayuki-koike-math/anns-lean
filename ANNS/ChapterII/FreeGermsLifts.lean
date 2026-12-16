module

public import ANNS.ChapterII.FreeGermsMap

/-! # ANNS II.3.103, Stacks 01C6. A finite set of coordinates suffices to lift any prescribed germ. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}

variable (p : FrameGerms.Data M U I)

theorem finite_germ (hx : x ∈ U) (v : stalk M x) :
    ∃ (s : Finset I) (r : s → X.presheaf.stalk x),
      ∑ i : s, r i • p.atPoint x hx i = v := by
  let e := p.atPoint x hx
  let t := e.repr v
  refine ⟨t.support,fun i ↦ t i,?_⟩
  have he := e.linearCombination_repr v
  rw [Finsupp.linearCombination_apply,Finsupp.sum,← Finset.sum_attach] at he
  exact he

theorem lift_germ (k : V ≤ U) (hx : x ∈ V) (v : stalk M x) :
    ∃ (W : Opens X) (l : W ≤ V) (hw : x ∈ W)
      (b : (localFree U I).val.obj (op (Over.mk (homOfLE (l.trans k))))),
        germ M hw (combine p (Over.mk (homOfLE (l.trans k))) b) = v := by
  obtain ⟨s,r,hr⟩ := finite_germ p (k hx) v
  obtain ⟨W,l,hw,a,ha⟩ := simultaneous hx r
  let D := Over.mk (homOfLE (l.trans k))
  refine ⟨W,l,hw,∑ i : s, gen D (i : I) (a i),?_⟩
  rw [map_sum,map_sum]
  refine (Finset.sum_congr rfl ?_).trans hr
  intro i _
  rw [combine_gen,germ_smul,germ_res,p.agree]
  exact congrArg (· • germ M (k hx) (p.v i)) (ha i)

end ANNS.ChapterII.Ringed.FreeGerms
