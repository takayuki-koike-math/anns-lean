module

public import ANNS.ChapterI.CousinPullback
public import ANNS.ChapterI.FlatSimplyConnectedTrivialization

/-! # Constructed parallel gauges on simply connected open subsets

The ambient bundle may be nontrivial. Only the open subset is assumed
simply connected. Its gauge is constructed from the actual pullback
covering, and retains the original ambient transition functions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set TopologicalSpace

namespace ANNS.CousinData.Cocycle

variable {ι X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    (c : Cocycle ι X G) (U : Opens X)

structure LocalFlatGauge where
  gauge : ι → X → G
  locally_constant : ∀ i,IsLocallyConstant (fun x : ↥((U : Set X) ∩ c.U i) ↦ gauge i x)
  transition : ∀ i j x,x ∈ U → x ∈ c.U i → x ∈ c.U j →
    gauge i x*c.transition i j x=gauge j x

variable (hc : c.IsFlat) [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]

def localFlatGauge : LocalFlatGauge c U := by
  classical
  let f : C(U,X) := ⟨Subtype.val,continuous_subtypeVal⟩
  let d := c.pullback f
  have hd : d.IsFlat := c.pullback_isFlat f hc
  let g (i : ι) (x : X) : G := if hx : x ∈ U then d.flatGauge hd i ⟨x,hx⟩ else 1
  refine ⟨g,?_,?_⟩
  · intro i
    let a : ↥((U : Set X) ∩ c.U i) → ↥(d.U i) :=
      fun x ↦ ⟨⟨x.val,x.property.1⟩,x.property.2⟩
    have ha : Continuous a := (continuous_subtypeVal.subtype_mk _).subtype_mk _
    have h := (d.flatGauge_locallyConstant hd i).comp_continuous ha
    have he : (fun x : ↥((U : Set X) ∩ c.U i) ↦ g i x)=
        (fun x ↦ d.flatGauge hd i (a x)) := by
      funext x
      exact dite_eq_left x.property.1
    rw [he]
    exact h
  · intro i j x hx hi hj
    have h := d.flatGauge_transition hd i j ⟨x,hx⟩ hi hj
    have he := congrArg (fun z : G ↦ z*d.flatGauge hd j ⟨x,hx⟩) h
    dsimp [g]
    rw [dite_eq_left hx,dite_eq_left hx]
    change d.flatGauge hd i ⟨x,hx⟩*d.transition i j ⟨x,hx⟩=d.flatGauge hd j ⟨x,hx⟩
    simpa only [mul_assoc,inv_mul_cancel,mul_one,one_mul] using he

end ANNS.CousinData.Cocycle
