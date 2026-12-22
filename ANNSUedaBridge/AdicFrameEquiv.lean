module

public import ANNSUedaBridge.AdicFrameRegular

/-! # ANNS IV.6.1–4 and IV.6.15. Canonical equivalence of the compatible frame data -/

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

open Change Change.Tower
namespace Completed
variable {D : DefiningIdeal L.object} (a : P.Completed J)

variable (e : J.support = D.support) (q : Change.Model.Finer J D)

theorem ext_values {a b : P.Completed J}
    (h : ∀ i (x : X) (hx : x ∈ J.support) (hi : x ∈ P.U i),
      a.entries i x hx hi = b.entries i x hx hi) : a = b := by
  have c : a.frame = b.frame := by
    funext n
    have v : (a.frame n).val = (b.frame n).val := by
      funext i x hx hi
      exact Units.ext (congrArg (Tower.level _ n) (h i x hx hi))
    revert v
    cases a.frame n
    cases b.frame n
    intro v
    congr
  cases a
  cases b
  congr

theorem back (r : Change.Model.Finer D J) :
    (a.transfer e q).transfer e.symm r = a := by
  apply ext_values
  intro i x hx hi
  exact Tower.cancel (Change.Model.refines q x) (Change.Model.refines r x) (a.entries i x hx hi)

def equiv (P : Transition L I) (e : J.support = D.support)
    (q : Change.Model.Finer J D) (r : Change.Model.Finer D J) :
    P.Completed J ≃ P.Completed D where
  toFun a := a.transfer e q
  invFun b := b.transfer e.symm r
  left_inv a := a.back e q r
  right_inv b := b.back e.symm r q

end Completed
end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
