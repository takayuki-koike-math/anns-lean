module

public import ANNSUedaBridge.HermanBranchPeriod

/-! # ANNS III.3.11. The two local expressions give one analytic function. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
def branchRegion (A d : ℝ) := straightRegion A d ∪ crossingRegion A d

def advanceAt (A d : ℝ) (F J : ℂ → ℂ) (z : ℂ) :=
  if z ∈ straightRegion A d then straight J z else crossStep A d F J z

theorem branchRegion_open (A d : ℝ) : IsOpen (branchRegion A d) :=
  (straightRegion_open A d).union (crossingRegion_open A d)

theorem advance_straight (i : z ∈ straightRegion A d) :
    advanceAt A d F J z = straight J z := ite_eq_left i

theorem PeriodData.advance_cross (a : PeriodData A d r F J) (i : z ∈ crossingRegion A d) :
    advanceAt A d F J z = crossStep A d F J z := by
  rw [advanceAt]
  split
  next j => exact (a.same j i).symm
  rfl

theorem PeriodData.advance_reg (a : PeriodData A d r F J) :
    AnalyticOnNhd ℂ (advanceAt A d F J) (branchRegion A d) := by
  rintro z (h|h)
  · apply (a.straight_value h).2.congr
    filter_upwards [(straightRegion_open _ _).mem_nhds h] with v b
    exact (advance_straight b).symm
  apply (a.crossing_value h).2.congr
  filter_upwards [(crossingRegion_open _ _).mem_nhds h] with v b
  exact (a.advance_cross b).symm
end Herman
end
end ANNS.ChapterIII.Dynamics
