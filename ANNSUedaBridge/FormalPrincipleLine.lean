module

public import ANNSUedaBridge.FormalAnalyticFrame

/-! # ANNS IV.6.15, arbitrary dimension. The formal principle on strongly one-convex manifolds -/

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

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

variable {I K : Type} {J : DefiningIdeal L.object}

namespace Transition
variable {P : Transition L I}

open Exceptional Contraction Exhaustion Plurisubharmonic.Space
variable [T2Space X] [SecondCountableTopology X]

/-- Any compatible formal frame supplies some analytic frame. The latter
need not induce the specified formal frame. -/
theorem trivial_of_completion (c : IsCompact J.support)
    (r : RossiBasis (example_2_31_i L.manifold) J.support)
    (h : P.Covers J.support) (F : Completed P J) :
    P.TrivialNear J.support := by
  obtain ⟨K,_,⟨S⟩⟩ := normalize (F.frame 0) c h
  let a := example_2_31_i L.manifold
  obtain ⟨W,cw,w,_,n,b⟩ := formula_308 (R:=L.object) (U:=S.region) a r S.contains
  obtain ⟨v,hv⟩ := Window.primitive S n W (open_complex a W) w b
  exact Window.trivial S n W v hv w cw

/-- IV.6.15 in the holomorphic transition function model. This works for an
arbitrary defining ideal sheaf with the given support, even without using
its coherence. The ambient atlas has no purity or dimension restriction. -/
theorem theorem_6_15 (s : StronglyOneConvex (example_2_31_i L.manifold))
    (z : J.support = compactLocus L.object) : FPLB J := by
  have c : IsCompact J.support := RossiTest.compact_center (L:=L) s z
  have r : RossiBasis (example_2_31_i L.manifold) J.support :=
    RossiTest.rossi_basis (L:=L) s z
  exact fun {_} _ h F => trivial_of_completion c r h F

theorem analytic_frame (s : StronglyOneConvex (example_2_31_i L.manifold))
    (z : J.support = compactLocus L.object)
    (h : P.Covers J.support) (F : Completed P J) :
    P.TrivialNear J.support := theorem_6_15 s z P h F

end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
