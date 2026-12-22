module

public import ANNSUedaBridge.FormalSectionEnlarge

/-! # ANNS IV.6.15, arbitrary dimension. A criterion independent of the chosen family of frames -/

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

namespace Bundle
open AlgebraicGeometry Descent
variable {W : Opens X}
variable {M : Sheaf L W} {S T : Opens W}

variable (b : Framing M)


open Exceptional Contraction Exhaustion Plurisubharmonic.Space
variable {J : DefiningIdeal L.object}

theorem complete_of_trivial (q : TrivialNear M J.support) :
    Nonempty ((transition b).Completed J) := by
  obtain ⟨S,k,⟨E⟩⟩ := q
  exact ⟨(sectionOf b E k).complete⟩

theorem complete_iff (c : J.support ⊆ (W : Set X)) (t : Transition.FPLB J) :
    Nonempty ((transition b).Completed J) ↔ TrivialNear M J.support :=
  ⟨fun u => trivial_of_completion c t ⟨b,u⟩, complete_of_trivial b⟩

theorem formal_iff (m : Modules.Invertible M)
    (c : J.support ⊆ (W : Set X)) (t : Transition.FPLB J) :
    FormallyTrivial M J ↔ TrivialNear M J.support := by
  obtain ⟨a⟩ := Framing.frames_iff.mpr m
  exact ⟨trivial_of_completion c t,fun q => ⟨a,complete_of_trivial a q⟩⟩

variable [T2Space X] [SecondCountableTopology X]

theorem analytic_iff_formal (s : StronglyOneConvex (example_2_31_i L.manifold))
    (z : J.support = compactLocus L.object) (c : J.support ⊆ (W : Set X))
    (m : Modules.Invertible M) :
    TrivialNear M J.support ↔ FormallyTrivial M J :=
  (formal_iff m c (Transition.theorem_6_15 s z)).symm

theorem independent (b' : Framing M)
    (s : StronglyOneConvex (example_2_31_i L.manifold))
    (z : J.support = compactLocus L.object) (c : J.support ⊆ (W : Set X)) :
    Nonempty ((transition b).Completed J) ↔ Nonempty ((transition b').Completed J) :=
  (complete_iff b c (Transition.theorem_6_15 s z)).trans
    (complete_iff b' c (Transition.theorem_6_15 s z)).symm

end Bundle
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
