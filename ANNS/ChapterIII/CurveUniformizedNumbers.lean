module

public import ANNS.ChapterIII.CurveUniformizedLines

/-! # ANNS v1.2 pp.516–517, III.2.177–178. The degree of the reference line as a function of the genus -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveUniformization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open WeierstrassPlane
open ANNS.ChapterIII.FiberExpansion
open scoped LinearAlgebra.Projectivization

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}

open Atlas Tangent CurveReference CurveIntegration
attribute [local instance] CurveIndex.carrierCompact

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1)


/-- The integer r in the three cases of the proof. -/
def number (g : ℕ) : ℕ :=
  if g = 0 then 1 else if g = 1 then 3 else 2 * g - 2

theorem number_zero : number 0 = 1 := rfl
theorem number_one : number 1 = 3 := rfl

theorem number_large {g : ℕ} (h : 1 < g) : number g = 2 * g - 2 := by
  rw [number,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem number_pos (g : ℕ) : 0 < number g := by
  unfold number
  split
  · decide
  split
  · decide
  omega

theorem reference_degree (w : Model A) :
    algebraicDegree b (Line.cl (reference b w)) = (number (genus A) : ℤ) := by
  cases w with
  | sphere s =>
    rw [SphereDifferential.sphere_genus b s,number_zero]
    exact (sphere_reference b s).1
  | torus P _ u =>
    rw [(EllipticDifferential.onCurve_degree b P.lattice u).2,number_one]
    exact (elliptic_reference b P u).1
  | hyperbolic hp u =>
    have h := genus_of_disk b hp u
    rw [number_large h]
    change algebraicDegree b (canonicalClass b) = _
    rw [canonical_degree]
    omega

theorem reference_degree_positive (w : Model A) :
    0 < algebraicDegree b (Line.cl (reference b w)) := by
  rw [reference_degree]
  exact_mod_cast number_pos _

end ANNS.ChapterIII.ComplexGeometry.CurveUniformization
