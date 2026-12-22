module

public import ANNSUedaBridge.FormalBundleIso
public import ANNSUedaBridge.FormalCompareNatural

/-! # ANNS IV.6.1–4 and IV.6.15. Exterior scalar functions induced by a sheaf isomorphism -/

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

variable (b : Framing M) (c : Framing N) (E : N.over S ≅ M.over S)


namespace Scalar
open Coordinates

abbrev place (S : Opens W) (p : b.I × c.I) : Opens W :=
  S ⊓ chart b p.1 ⊓ chart c p.2

def read (p : b.I × c.I) : Sec L (place b c S p) :=
  value E (b.frame p.1) (c.frame p.2) (inf_le_left.trans inf_le_left)
    (inf_le_left.trans inf_le_right) inf_le_right

theorem present (p : b.I × c.I) (u : x ∈ spread S)
    (h : x ∈ ((transition b).difference (transition c)).U p) :
    x ∈ spread (place b c S p) := by
  let y : W := ⟨x,spread_le u⟩
  exact (spread_iff y).mpr ⟨⟨(spread_iff y).mp u,(spread_iff y).mp h.1⟩,(spread_iff y).mp h.2⟩

theorem pt_value (p : b.I × c.I) (t : T ≤ S) (h : T ≤ chart b p.1)
    (k : T ≤ chart c p.2) (y : T) :
    showSec (read b c E p) y.val.val =
      pt L y (value E (b.frame p.1) (c.frame p.2) t h k) := by
  let s : T ≤ place b c S p := le_inf (le_inf t h) k
  refine (showSec_pt (read b c E p) ⟨y.val,s y.property⟩).trans
    ((pt_res s (read b c E p) y).symm.trans ?_)
  apply congrArg (pt L y)
  exact Coordinates.res E (b.frame p.1) (c.frame p.2)
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right s

end Scalar
end Bundle
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
