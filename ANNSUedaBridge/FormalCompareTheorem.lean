module

public import ANNSUedaBridge.FormalCompareComplete

/-! # ANNS IV.6.1–4 and IV.6.15. Formal uniqueness and change of defining ideal -/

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
variable {M N : Sheaf L W} {S T : Opens W}

variable (b : Framing M) (c : Framing N)
variable {J : DefiningIdeal L.object}

open Exceptional Contraction Exhaustion Plurisubharmonic.Space
variable [T2Space X] [SecondCountableTopology X]
  (s : StronglyOneConvex (example_2_31_i L.manifold))
  (z : J.support = compactLocus L.object)
  (h : J.support ⊆ (W : Set X))
include s z h

/-- IV.6.2 for the models in IV.6.15. The conclusion only asserts the
existence of some analytic isomorphism on a possibly smaller neighborhood. -/
theorem formal_uniqueness (v : FormalIso N M J) :
    ∃ S : Opens W, J.support ⊆ (spread S : Set X) ∧ Nonempty (N.over S ≅ M.over S) :=
  iso_of_completion h (Transition.theorem_6_15 s z) v

theorem isomorphic_iff_formal (m : Modules.Invertible M) (n : Modules.Invertible N) :
    IsoNear N M J.support ↔ FormalIso N M J :=
  (isomorphic_iff m n h (Transition.theorem_6_15 s z)).symm

/-- IV.6.3, for this class of spaces. Neither ideal has to be radical. -/
theorem same_support {D : DefiningIdeal L.object} (d : D.support = J.support)
    (m : Modules.Invertible M) (n : Modules.Invertible N) :
    FormalIso N M J ↔ FormalIso N M D := by
  rw [← isomorphic_iff_formal s z h m n,
    ← isomorphic_iff_formal s (d.trans z) (d.symm ▸ h) m n,d]

end Bundle
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
