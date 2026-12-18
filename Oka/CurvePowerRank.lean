module

public import Oka.CurvePowerMap

/-! The direct image of the structure sheaf has rank n+1 throughout the base. The unique point over zero has precisely that multiplicity. -/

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


theorem proper_on_O : ProperSupport (f n) O :=
  properSupport_of_proper (proper n) O

theorem unit_coherent : Coherent A.R O := Atlas.coherent plane.atlas

theorem unique_origin : Fiber (f n) origin = {origin} := by
  ext x
  change power n x = origin ↔ x = origin
  rw [Subtype.ext_iff,Subtype.ext_iff]
  change x.val^(n+1) = 0 ↔ x.val = 0
  exact ⟨fun h => eq_zero_of_pow_eq_zero h,fun h => by rw [h,zero_pow (Nat.succ_ne_zero n)]⟩

theorem dimension_origin : numbers plane (family n) O 0 origin = n+1 :=
  ramification plane plane (hol n) origin origin (n+1) (pull_origin n)

theorem dimension (p : Line) : numbers plane (family n) O 0 p = n+1 := by
  let _ : PreconnectedSpace Line := isPreconnected_iff_preconnectedSpace.mp isPreconnected_univ
  exact (finite_constant plane (family n) O 0 plane.atlas (regular n) (proper_on_O n)
    unit_coherent (finite n) origin p).trans (dimension_origin n)

theorem higher (p : Line) (q : ℕ) : numbers plane (family n) O (q+1) p = 0 :=
  finite_higher plane (family n) O q plane.atlas (regular n) (proper_on_O n)
    unit_coherent (finite n) p

theorem comparison (p : Line) (q : ℕ) : BijectiveAt plane (family n) O q plane.atlas p :=
  finite_base_change plane (family n) O q plane.atlas (regular n) (proper_on_O n)
    unit_coherent (finite n) p

theorem jets (p : Line) (m : ℕ) : thickNumbers plane (family n) O 0 p m = m * (n+1) := by
  have hp := finite_regular_point plane (family n) O plane.atlas (regular n) (proper_on_O n)
    unit_coherent (finite n) p
  rw [thick_regular plane (family n) O 0 plane.atlas (regular n) (proper_on_O n)
    unit_coherent hp m,dimension]

theorem locally_free (p : Line) :
    ∃ U : Opens Line, p ∈ U ∧ ∃ (J : Type) (_ : Fintype J), Fintype.card J = n+1 ∧
      Nonempty ((push (hol n).ringMap O).over U ≅ SheafOfModules.free (R := A.R.over U) J) := by
  have he := finite_trivialization plane (family n) O plane.atlas (regular n) (proper_on_O n)
    unit_coherent (finite n) p
  rw [dimension] at he
  exact he

end Oka.Grauert.PowerMap
