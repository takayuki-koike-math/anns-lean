module

public import ANNSUedaBridge.FormalIVReductionPull
public import ANNS.ChapterIII.ReductionMap

/-! # ANNS IV.2.14–16. Comparing the two sheaves of functions on a reduced complex space -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace ValueTransport
open Reduction
variable {R T : LocRingSpC} {U : Opens R.space} {V : Opens T.space}
variable {h : IsComplexSpace R} {k : IsComplexSpace T}

open Oka.Grauert

theorem to_functions (h : IsComplexSpace R) (d : Reduced R) :
    Pull (ThickModel.functions h) (ReducedFunctions.functions h d) id := by
  intro A B i b
  let l : A ≤ B := fun _ a => i a
  let v := R.space.presheaf.map (homOfLE l).op b
  refine ⟨(nil R).restriction A v,fun p _ => ?_⟩
  exact (ThickModel.value_eq p v h).trans (AnalyticGeometry.value_res (R := R) l b p)

theorem from_functions (h : IsComplexSpace R) (d : Reduced R) :
    Pull (ReducedFunctions.functions h d) (ThickModel.functions h) id := by
  intro A B i b
  let j := (Reduction.fixed d).inv
  have e (x : R.space) : j.val.base x = (topology R).symm x := by
    apply (topology R).injective
    exact (congrArg (fun f : R ⟶ R => f.val.base x) (Reduction.fixed d).inv_hom_id).trans
      ((topology R).apply_symm_apply x).symm
  have u : MapsTo j.val.base (A : Set R.space) ((nil R).pre B) := by
    intro p hp
    rw [e]
    exact i hp
  obtain ⟨s,t⟩ := represented_pull j u b
  refine ⟨s,fun x hx => (t x (u x.property)).trans ?_⟩
  exact congrArg (fun y : (nil R).pre B => (object R).value y b) (Subtype.ext (e x.val))

theorem reduced_open (h : IsComplexSpace R) (d : Reduced R)
    (s : SteinOpen (ReducedFunctions.functions h d) U) :
    SteinOpen (ThickModel.functions h) U := by
  let _ := h.hausdorff
  exact stein_open (e := Homeomorph.refl _) (to_functions h d) (from_functions h d)
    (U := U) (V := U) (fun _ => Iff.rfl) s

end ValueTransport

end ANNS.ChapterIV.SteinLimit
