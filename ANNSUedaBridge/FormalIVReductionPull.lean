module

public import ANNSUedaBridge.FormalIVFunctionPull
public import ANNS.ChapterII.RingedReconstructTransitions
public import ANNS.ChapterIII.SteinSpaceCriterion
public import ANNSUedaBridge.FormalSpaceDefinition

/-! # ANNS IV.2.14–16. Transport on functions along a morphism on reductions -/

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

theorem represented_pull (f : R ⟶ T) (i : MapsTo f.val.base (U : Set R.space) (V : Set T.space))
    (s : Ringed.Sections T.space V) :
    ∃ a : Ringed.Sections R.space U, ∀ p : U, ∀ hp : f.val.base p.val ∈ V,
      R.value p a = T.value (U := V) ⟨f.val.base p.val,hp⟩ s := by
  let g (y : T.space) := if a : y ∈ V then T.value (U := V) ⟨y,a⟩ s else 0
  have t : LocRingSpC.Represents (X := T) V g :=
    ⟨s,fun p => by simp only [g,dite_eq_left p.property]⟩
  obtain ⟨b,d⟩ := LocRingSpC.represents_pull t f
  let j : U ≤ (Opens.map f.val.base).obj V := fun _ v => i v
  refine ⟨R.space.presheaf.map (homOfLE j).op b,fun p hp => ?_⟩
  exact (AnalyticGeometry.value_res (R := R) j b p).trans
    ((d ⟨p.val,j p.property⟩).trans (by simp only [Function.comp_apply,g,dite_eq_left hp]))

theorem from_reduced (h : IsComplexSpace R) (k : IsComplexSpace T)
    (j : R.space → T.space) (f : object R ⟶ object T)
    (e : ∀ p, f.val.base ((topology R).symm p) = (topology T).symm (j p)) :
    Pull (ThickModel.functions h) (ThickModel.functions k) j := by
  intro A B i s
  have m : MapsTo f.val.base ((nil R).pre A) ((nil T).pre B) := by
    intro p hp
    have q : f.val.base p = (topology T).symm (j (topology R p)) :=
      (congrArg f.val.base ((topology R).symm_apply_apply p).symm).trans (e _)
    rw [q]
    exact i (show topology R p ∈ A from hp)
  obtain ⟨a,l⟩ := represented_pull f m s
  refine ⟨a,fun p hp => ?_⟩
  let z := ThickModel.point (R := R) p
  refine (l z (m z.property)).trans ?_
  exact congrArg (fun u : (nil T).pre B => (object T).value u s) (Subtype.ext (e p.val))

theorem stein_space (h : IsComplexSpace R) (k : IsComplexSpace T)
    (j : R.space ≃ₜ T.space)
    (p : Pull (ThickModel.functions h) (ThickModel.functions k) j)
    (q : Pull (ThickModel.functions k) (ThickModel.functions h) j.symm)
    (s : SteinSpace T) : SteinSpace R := by
  let _ := h.hausdorff
  exact (stein_iff_oka h).mpr (stein p q (s.oka k))

end ValueTransport

end ANNS.ChapterIV.SteinLimit
