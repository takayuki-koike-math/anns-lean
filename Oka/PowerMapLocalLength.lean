module

public import Oka.CurveLocalRank
public import Oka.CurvePowerRank

/-! On the branched power map the canonical local levels have lengths m times the degree, also over the branch point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.PowerMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening Parameter Curve
open LineSupport
local instance : LocallyCompactSpace Line := isClosed_univ.locallyCompactSpace
variable (n : ℕ)


open TopFibre CohomologicalDimension

theorem relative_eq (p : Line) : relative O p plane.atlas (proper_on_O n) = 0 :=
  (relative_zero O p plane.atlas plane.atlas (proper_on_O n) (hol n) (unthick A) unit_coherent).mpr
    (((finite n).1 p).subset inter_subset_right)

theorem special (p : Line) :
    first (family n) O 0 plane.atlas.scalars plane.atlas p = n + 1 := by
  rw [first_eq (family n) O 0 plane.atlas.scalars p plane.atlas plane.atlas
    (proper_on_O n) unit_coherent (relative_eq n p).le,LocalRank.curve_size]
  exact ((numbers_eq_iff plane (family n) O 0 plane.atlas (regular n) (proper_on_O n)
    unit_coherent p).mpr (comparison n p 0)).symm.trans (dimension n p)

theorem frame_near (p : Line) : LocalRank.FreeNear (Parameter.image (family n) O 0) p (n+1) :=
  (TopFibre.finite_near (family n) O p plane.atlas plane.atlas (proper_on_O n) unit_coherent
    (((finite n).1 p).subset inter_subset_right) _).mp (Eventually.of_forall (special n))

theorem levels (p : Line) (m : ℕ) :
    number (family n) O 0 plane.atlas.scalars plane.atlas m p = m * (n+1) := by
  rw [equality (family n) O 0 plane.atlas.scalars p plane.atlas plane.atlas (proper_on_O n)
    unit_coherent rfl (relative_eq n p).le _ (frame_near n p),LocalRank.curve_ringLength plane,Nat.mul_comm]

theorem higher_levels (p : Line) (q m : ℕ) :
    number (family n) O (q+1) plane.atlas.scalars plane.atlas m p = 0 :=
  higher_zero (family n) O (q+1) plane.atlas.scalars p plane.atlas plane.atlas (proper_on_O n)
    unit_coherent rfl (by rw [relative_eq]; exact Nat.zero_lt_succ _) m

end Oka.Grauert.PowerMap
