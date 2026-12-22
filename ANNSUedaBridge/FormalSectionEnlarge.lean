module

public import ANNSUedaBridge.FormalBundlePrinciple
public import ANNSUedaBridge.FormalSectionAnalytic

/-! # ANNS IV.6.15, arbitrary dimension. Coordinates of the frame obtained on a smaller neighborhood -/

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


/-- Append the chart of a given frame to an arbitrary trivializing family. -/
def enlarge (E : Frame M S) : Framing M where
  I := Option b.I
  family i := match i with
    | some i => b.family i
    | none => S
  total := by
    apply top_unique
    refine le_trans b.total.ge (iSup_le fun i => ?_)
    exact le_iSup (fun z : Option b.I => match z with
      | some j => b.family j
      | none => S) (some i)
  frame := fun
    | some i => b.frame i
    | none => E

def sectionOf (E : Frame M S) (v : Z ⊆ spread S) : Transition.Section (transition b) Z where
  V := spread S
  contains := v
  val i := (transition (enlarge b E)).g (some i) none
  hol i x hv hi := (transition (enlarge b E)).hol (some i) none x hi hv
  ne i x hv hi := (transition (enlarge b E)).ne (some i) none x hi hv
  law i j x hv hi hj := (transition (enlarge b E)).law (some i) (some j) none x hi hj hv

end Bundle
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
