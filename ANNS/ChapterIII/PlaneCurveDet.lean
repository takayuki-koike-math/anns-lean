module

public import ANNS.ChapterIII.PlaneCurveJacobian
public import ANNS.ChapterIII.ProjectiveTwist

/-! # ANNS Exercise III.3. The transition of the canonical bundle has the tautological cube and the chart signs -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

variable {i j : Ind} {z : H 2} {x : Plane}

abbrev windows (i : Ind) : Opens Plane := Tautological.window (pivot i)
abbrev taut := Tautological.bundle (basis 2)
abbrev canonical := Tangent.canonical (pureStd 2)
abbrev tau (i j : Ind) (x : Plane) := (taut.data.transition (pivot i) (pivot j) x).val 0 0

theorem cover_windows : iSup windows = ⊤ := by
  apply top_unique
  intro x _
  exact Opens.mem_iSup.mpr (ProjectiveAtlas.cover (basis 2) x)

theorem canonical_window (i : Ind) :
    (canonical.data.U (axis i)) = windows i := by
  ext x
  change x ∈ ((pureStd 2).coord (axis i)).source ↔ _
  rw [axis_chart]
  rfl

theorem change_at (hi : x ∈ windows i) (hj : x ∈ windows j) :
    point (pivot i) (ratios (pivot i) x) ∈ (localMap (pivot j)).source := by
  rw [point_ratios _ hi]
  exact hj

theorem tau_at (hi : x ∈ windows i) (hj : x ∈ windows j) :
    tau i j x = (radial i j (ratios (pivot i) x))⁻¹ := by
  have h := radial_ne (change_at hi hj)
  have ht := Tautological.transition_mk (basis 2) (d:=pivot i) (e:=pivot j)
    (vector_ne (pivot i) (ratios (pivot i) x)) h (by rw [lead_vector]; exact one_ne_zero)
  change tau i j (point (pivot i) (ratios (pivot i) x)) = _ at ht
  rw [point_ratios _ hi,lead_vector,one_div] at ht
  exact ht

theorem canonical_coefficient (hi : x ∈ windows i) (hj : x ∈ windows j) :
    sign j * (canonical.data.transition (axis i) (axis j) x).val 0 0 =
      sign i * tau i j x ^ 3 := by
  have hi' : x ∈ ((pureStd 2).coord (axis i)).source := by rw [axis_chart]; exact hi
  have hj' : x ∈ ((pureStd 2).coord (axis j)).source := by rw [axis_chart]; exact hj
  let v : H 2 := ![1,0]
  let w : H 2 := ![0,1]
  have ha : Adjunction.area v w = 1 := by simp [Adjunction.area,v,w]
  have h := Adjunction.velocity_area (X:=TopCat.of Plane) (pureStd 2) hi' hj' v w
  rw [ha,mul_one,Atlas.Pure.velocity,axis_chart,axis_chart] at h
  have he := radial_jacobian (change_at hi hj) v w
  rw [ha,mul_one] at he
  rw [tau_at hi hj,inv_pow,← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ (radial_ne (change_at hi hj))),
    mul_comm]
  exact (congrArg (fun y => radial i j (ratios (pivot i) x) ^ 3 * (sign j * y)) h.symm).trans he.symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
