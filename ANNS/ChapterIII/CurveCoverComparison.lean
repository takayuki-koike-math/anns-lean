module

public import ANNS.ChapterIII.CurveOrbitPeriods
public import ANNS.ChapterIII.AtlasContractible
public import ANNS.ChapterIII.LiftHolomorphic
public import ANNS.ChapterIII.AtlasIsomorphisms

/-! # ANNS III.2.178. A pointed isomorphism of arbitrary simply connected analytic coverings -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation


open Function
open Metric
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {p : ℂ → X} {z w : ℂ} {A : Atlas X}

variable {B : Atlas Y} {C : Atlas Z}
variable {q : Y → X} {r : Z → X} (hq : IsCoveringMap q) (hr : IsCoveringMap r)

theorem lift_regular (hB : Atlas.Lift.LocalBiholo A hq.isLocalHomeomorph B)
    (hC : Atlas.Lift.LocalBiholo A hr.isLocalHomeomorph C)
    (f : C(Y,Z)) (hf : r ∘ f = q) : B.Regular C f := by
  have he := Atlas.Lift.unique A hr.isLocalHomeomorph hC
  intro y
  have h : B.RegularAt (Atlas.Lift.atlas A hr.isLocalHomeomorph) f y :=
    Atlas.Lift.lift A hr.isLocalHomeomorph f.continuous.continuousAt (by rw [hf];exact hB.1 y)
  exact (he.2 (f y)).comp h

theorem cover_equiv [SimplyConnectedSpace Y] [SimplyConnectedSpace Z]
    (hB : Atlas.Lift.LocalBiholo A hq.isLocalHomeomorph B)
    (hC : Atlas.Lift.LocalBiholo A hr.isLocalHomeomorph C)
    {y : Y} {z : Z} (h : r z = q y) :
    ∃ e : B.Biholo C, e.e y = z ∧ r ∘ e.e = q := by
  let _ := B.locally_path_connected
  let _ := C.locally_path_connected
  obtain ⟨f,⟨fy,hf⟩,_⟩ := hr.existsUnique_continuousMap_lifts ⟨q,hq.continuous⟩ y z h
  obtain ⟨g,⟨gz,hg⟩,_⟩ := hq.existsUnique_continuousMap_lifts ⟨r,hr.continuous⟩ z y h.symm
  have eqf : r ∘ f = q := hf
  have eqg : q ∘ g = r := hg
  have hl : LeftInverse g f := by
    have eh : g ∘ f = id := by
      apply hq.eq_of_comp_eq (g.continuous.comp f.continuous) continuous_id _ y
      · exact (congrArg g fy).trans gz
      · rw [← comp_assoc,eqg,eqf,comp_id]
    exact fun x => congrFun eh x
  have ht : RightInverse g f := by
    have eh : f ∘ g = id := by
      apply hr.eq_of_comp_eq (f.continuous.comp g.continuous) continuous_id _ z
      · exact (congrArg f gz).trans fy
      · rw [← comp_assoc,eqf,eqg,comp_id]
    exact fun x => congrFun eh x
  exact ⟨⟨⟨f,g,hl,ht⟩,lift_regular hq hr hB hC f eqf,lift_regular hr hq hC hB g eqg⟩,fy,eqf⟩

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
