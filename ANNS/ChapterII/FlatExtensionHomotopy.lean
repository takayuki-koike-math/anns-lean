module

public import ANNS.ChapterII.FlatExtensionLift

/-! # II.3.117. Homotopic maps induce the same flat bundle class -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
variable {X : TopCat.{0}}

namespace FlatClass
open OrderedCech.Comparison.Trace
namespace Extension
open scoped Classical
open Topology Filter unitInterval

open Transport

variable {Y : TopCat.{0}} {ι κ G : Type} [CommGroup G] [TopologicalSpace G]
    (c : Cocycle ι X G) (hc : c.IsFlat) {f g : C(Y,X)} (H : ContinuousMap.Homotopy f g)

def endpointGauge (i : ι × ι) (x : Y) : G :=
  if h : x ∈ W c f g i then (factor (c.discrete hc) H i ⟨x,h⟩).ofTopology else 1

theorem endpointGauge_eq (i : ι × ι) (x : Y) (h : x ∈ W c f g i) :
    endpointGauge c hc H i x = (factor (c.discrete hc) H i ⟨x,h⟩).ofTopology :=
  dite_eq_left h

theorem endpointGauge_local (i : ι × ι) :
    IsLocallyConstant (fun x : W c f g i ↦ endpointGauge c hc H i x.val) := by
  have e : (fun x : W c f g i ↦ endpointGauge c hc H i x.val) =
      WithTopology.ofTopology ∘ factor (c.discrete hc) H i :=
    funext fun x ↦ endpointGauge_eq c hc H i x x.property
  rw [e]
  exact (factor_local (c.discrete hc) H i).comp _

def alongHomotopy : Change (c.pullback f) (c.pullback g) (ι × ι) where
  W := W c f g
  opened i := ((c.isOpen_U _).preimage f.continuous).inter ((c.isOpen_U _).preimage g.continuous)
  cover x := by
    obtain ⟨i,hi⟩ := c.cover (f x)
    obtain ⟨j,hj⟩ := c.cover (g x)
    exact ⟨(i,j),hi,hj⟩
  l := Prod.fst
  r := Prod.snd
  left _ := Set.inter_subset_left
  right _ := Set.inter_subset_right
  ψ := endpointGauge c hc H
  cont i := continuousOn_iff_continuous_domRestrict.mpr (endpointGauge_local c hc H i).continuous

theorem alongHomotopy_compatible : (alongHomotopy c hc H).Compatible := by
  rw [Change.compatible_iff]
  intro i j x hi hj
  change endpointGauge c hc H i x * c.transition i.1 j.1 (f x) =
      c.transition i.2 j.2 (g x) * endpointGauge c hc H j x
  rw [endpointGauge_eq c hc H i x hi,endpointGauge_eq c hc H j x hj]
  exact congrArg WithTopology.ofTopology (factor_compatible (c.discrete hc) H i j x hi hj)

theorem class_homotopy (h : ContinuousMap.Homotopic f g) :
    cech (X := Y) (c.pullback f) (c.pullback_isFlat f hc) =
      cech (X := Y) (c.pullback g) (c.pullback_isFlat g hc) := by
  obtain ⟨h⟩ := h
  exact cech_eq_of_change _ _ (alongHomotopy c hc h) (alongHomotopy_compatible c hc h)
    (endpointGauge_local c hc h)

theorem class_pullback (d : Cocycle κ X G) (hd : d.IsFlat) (h : cech c hc = cech d hd)
    (f : C(Y,X)) :
    cech (X := Y) (c.pullback f) (c.pullback_isFlat f hc) =
      cech (X := Y) (d.pullback f) (d.pullback_isFlat f hd) := by
  obtain ⟨D,hD,hl⟩ := change_of_cech_eq _ _ h
  let E : Change (c.pullback f) (d.pullback f) (ι × κ) :=
    ⟨fun i ↦ f ⁻¹' D.W i,fun i ↦ (D.opened i).preimage f.continuous,
      fun x ↦ D.cover (f x),D.l,D.r,fun i _ hx ↦ D.left i hx,fun i _ hx ↦ D.right i hx,
      fun i x ↦ D.ψ i (f x),fun i ↦
        (D.cont i).comp f.continuous.continuousOn (fun _ hx ↦ hx)⟩
  refine cech_eq_of_change _ _ E (fun i j x hi hj ↦ hD i j (f x) hi hj) ?_
  exact fun i ↦ (hl i).comp_continuous (show Continuous
    (fun x : E.W i ↦ (⟨f x.val,x.property⟩ : D.W i)) from
      (f.continuous.comp continuous_subtypeVal).subtype_mk _)

end Extension
end FlatClass
end ANNS.ChapterII.Transition
