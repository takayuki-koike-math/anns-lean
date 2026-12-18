module

public import ANNS.ChapterIII.DivisorFrames
public import ANNS.ChapterII.RankDescentLine

/-! # ANNS III.2.65. Transition functions in the sign convention of (142) and (165) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Twist

variable {D E : Divisor R} {f g : (M R U)ˣ} {s t : M R U}

open RankDescent
open ANNS.ChapterII.Ringed.Descent.Frame (sec resM resR)

namespace Eqn

variable {q : (M R V)ˣ} {r : (M R W)ˣ} {Z : Opens R.space}
    (hf : Defines D f) (hq : Defines D q) (hr : Defines D r)

def change (i : W ≤ U) (j : W ≤ V) : (Sections R.space W)ˣ :=
  Descent.Frame.trans (chart hf).lineFrame (chart hq).lineFrame i j

theorem basis (i : W ≤ U) :
    Descent.Frame.vec (chart hf).lineFrame i 1 = frame (hf.res i) := by
  change (coord (hf.res i)).symm 1 = _
  exact (LinearEquiv.symm_apply_eq _).mpr (coord_frame _).symm

theorem coeff (i : W ≤ U) (j : W ≤ V) :
    (change hf hq i j).val = coord (hf.res i) (frame (hq.res j)) := by
  change Descent.Frame.val (chart hf).lineFrame i
    (Descent.Frame.vec (chart hq).lineFrame j 1) = _
  rw [basis]
  rfl

theorem ratio (i : W ≤ U) (j : W ≤ V) :
    holUnits R W (change hf hq i j) = resUnit i f / resUnit j q := by
  apply Units.ext
  change incl R W (change hf hq i j).val = _
  rw [coeff,coord_mul,mul_comm]
  rfl

theorem frame_change (i : W ≤ U) (j : W ≤ V) :
    frame (hq.res j) = (change hf hq i j).val • frame (hf.res i) := by
  rw [coeff]
  exact ((coord (hf.res i)).symm_apply_apply _).symm

theorem cocycle (i : Z ≤ U) (j : Z ≤ V) (k : Z ≤ W) :
    change hf hq i j * change hq hr j k = change hf hr i k :=
  Descent.Frame.trans_mul _ _ _ i j k

end Eqn

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
