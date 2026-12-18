module

public import ANNS.ChapterIII.PointPrimeDivisor
public import ANNS.ChapterIII.DivisorGlobalIdeal
public import ANNS.ChapterIII.DoublePointExample

/-! # ANNS III.2.65. A multiple point recovers III.2.31 including its nonreduced ideal -/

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

namespace Multiplicity

open Atlas.DoublePoint Principal Along


def multiple (k : ℕ) : Divisor base := principal base ⊤ (liftUnit (global_pow regZ (k+1)))

theorem eff (k : ℕ) : Effective (multiple k) := global_effective _

theorem weil (k : ℕ) : toWeil Atlas.line.manifold (multiple k) = (k+1) • single point := by
  change Principal.divisor Atlas.line.manifold (liftUnit (global_pow regZ (k+1))) = _
  rw [lift_pow regZ,divisor_pow,divisor_z]

theorem recovers (k : ℕ) : ideal (eff k) = power k :=
  global_ideal (eff k) (global_pow regZ (k+1)) rfl

theorem same_support : (ideal (eff 1)).support = (ideal (eff 0)).support := by
  rw [recovers,recovers,Atlas.DoublePoint.support,Atlas.DoublePoint.support]

theorem proper_containment :
    (ideal (eff 1)).atPoint center < (ideal (eff 0)).atPoint center := by
  rw [recovers,recovers,power_ideal,power_ideal,pow_one,← germ_ideal]
  exact strict

theorem not_iso : ¬Nonempty ((ideal (eff 1)).object ≅ (ideal (eff 0)).object) := by
  rw [recovers,recovers]
  exact fun ⟨e⟩ ↦ spaces_not_iso ⟨e.symm⟩

theorem double_point :
    toWeil Atlas.line.manifold (multiple 1) = 2 • single point ∧
    (ideal (eff 1)).atPoint center = Ideal.span {coordGerm ^ 2} ∧
    (ideal (eff 1)).atPoint center < Atlas.line.idealStalk {0} 0 := by
  refine ⟨weil 1,?_,?_⟩
  · rw [recovers,power_ideal]
  rw [recovers,power_ideal]
  exact strict

end Multiplicity

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
