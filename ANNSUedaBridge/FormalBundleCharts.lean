module

public import ANNSUedaBridge.FormalPrincipleLine
public import ANNS.ChapterII.RingedFraming

/-! # ANNS IV.6.15, arbitrary dimension. Transition functions of a locally free module of rank one -/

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
abbrev Space (L : ComplexGeometry.Atlas X) (W : Opens X) :=
  (surface L W).space.toRingedSpace
abbrev Sheaf (L : ComplexGeometry.Atlas X) (W : Opens X) := Modules.Mod (Space L W)

variable {M : Sheaf L W} {S T : Opens W}

def showSec (s : Sec L T) : X → ℂ := ComplexGeometry.Atlas.extend (outside s)
theorem showSec_pt (s : Sec L T) (y : T) : showSec s y.val.val = pt L y s :=
  (ComplexGeometry.Atlas.extend_eq (outside s) ⟨y.val.val,⟨y.val,y.property,rfl⟩⟩).trans
    (outside_pt s y)

theorem showSec_good (s : Sec L T) (hx : x ∈ spread T) : L.Good (showSec s) x :=
  ComplexGeometry.Atlas.extend_good (outside s) hx

variable (b : Framing M)

def coeff (i j : b.I) : Sec L (b.family i ⊓ b.family j) :=
  Frame.coeff (b.frame i) (b.frame j) inf_le_left inf_le_right

theorem coeff_pt (i j : b.I) (h : T ≤ b.family i) (k : T ≤ b.family j) (y : T) :
    showSec (coeff b i j) y.val.val =
      pt L y (Frame.coeff (b.frame i) (b.frame j) h k) := by
  have q := showSec_pt (coeff b i j) ⟨y.val,le_inf h k y.property⟩
  refine q.trans ((pt_res (L:=L) (le_inf h k) (coeff b i j) y).symm.trans ?_)
  apply congrArg (pt L y)
  change Frame.resR (le_inf h k) (Frame.coeff _ _ _ _) = _
  rw [Frame.coeff,← Frame.val_res,← Frame.vec_res,map_one]
  rfl

abbrev chart (i : b.I) : Opens W := b.family i

theorem overlap (i j : b.I) (a : x ∈ spread (chart b i)) (c : x ∈ spread (chart b j)) :
    x ∈ spread (chart b i ⊓ chart b j) := by
  let y : W := ⟨x,spread_le a⟩
  exact (spread_iff y).mpr ⟨(spread_iff y).mp a,(spread_iff y).mp c⟩

end Bundle
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
