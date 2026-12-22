module

public import ANNSUedaBridge.FormalBundleRecovery

/-! # ANNS IV.6.15, arbitrary dimension. Application to an invertible module over any neighborhood -/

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

def FormallyTrivial (M : Sheaf L W) (J : DefiningIdeal L.object) : Prop :=
  ∃ b : Framing M, Nonempty ((transition b).Completed J)

theorem invertible_of_formal (f : FormallyTrivial M J) : Modules.Invertible M :=
  Framing.frames_iff.mp ⟨f.choose⟩

theorem trivial_of_completion (c : J.support ⊆ (W : Set X)) (t : Transition.FPLB J)
    (f : FormallyTrivial M J) : TrivialNear M J.support := by
  obtain ⟨a,⟨F⟩⟩ := f
  exact trivial_of_transition a (t (transition a) (covers a c) F)

theorem example_6_4 (m : Modules.Invertible M) (h : x ∈ W) : TrivialNear M {x} := by
  obtain ⟨a⟩ := Framing.frames_iff.mpr m
  exact trivial_of_transition a ((transition a).at_point (covers a (singleton_subset_iff.mpr h)))

variable [T2Space X] [SecondCountableTopology X]

/-- IV.6.15. A compatible family of unit coordinates in all infinitesimal
neighborhoods implies an actual isomorphism over an open neighborhood of
the entire exceptional set, for the original sheaf of modules. -/
theorem theorem_6_15 (s : StronglyOneConvex (example_2_31_i L.manifold))
    (z : J.support = compactLocus L.object) (c : J.support ⊆ (W : Set X))
    (f : FormallyTrivial M J) :
    ∃ S : Opens W, J.support ⊆ (spread S : Set X) ∧ Nonempty
      (M.over S ≅ SheafOfModules.unit ((Modules.ring (Space L W)).over S)) :=
  trivial_of_completion c (Transition.theorem_6_15 s z) f

end Bundle
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
