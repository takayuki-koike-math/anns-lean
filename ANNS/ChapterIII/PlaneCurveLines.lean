module

public import ANNS.ChapterIII.PlaneCurveClass
public import ANNS.ChapterIII.PlaneChart
public import ANNS.ChapterIII.AxisDivisor
public import ANNS.ChapterIII.CrossingAxes
public import ANNS.ChapterIII.IntersectionPrime

/-! # ANNS Exercise III.3. Coordinate lines in the affine panels of the projective plane -/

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

open ANNS.ChapterII.SheafModules OrderedCech OrderedCech.Comparison Descent
open HolBundle.Line
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {A : Atlas X} {ι : Type} {W : ι → Opens X}

open QuotientCoherence (germAt)
open LocalEquation Fractions Principal Along LocRingSpC
attribute [local instance] PlaneCurve.countable PlaneCurve.connects
variable {d : ℕ} {i j : Ind} {x : Plane} {T : Opens Plane}

abbrev panel (i : Ind) : Surface.Panel (standard 2) := ⟨localMap (pivot i),standard_chart i,rfl⟩

def coordLine (i : Ind) : Equation 1 :=
  ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i, MvPolynomial.X_ne_zero _⟩

abbrev line (i : Ind) := (coordLine i).locus

theorem line_mk (i : Ind) {v : H 3} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ line i ↔ v i = 0 := by
  rw [line,Equation.mk_mem,coordLine,MvPolynomial.eval_X]

theorem line_iff (i : Ind) : x ∈ line i ↔ x ∉ windows i := by
  induction x using Projectivization.ind with
  | h v hv =>
    rw [line_mk,windows,Tautological.window,Opens.mem_mk,mem_chartDomain_mk,not_not]
    rfl

theorem preimage_line (i : Ind) (k : Fin 2) :
    (panel i).incl.val.base ⁻¹' line (i.succAbove k) = Node.axis k := by
  ext (z : H 2)
  change Projectivization.mk ℂ (normalizedVec i z) _ ∈ line (i.succAbove k) ↔ z k = 0
  rw [line_mk,vector_away]

theorem smooth_line_local (i : Ind) (k : Fin 2) {z : H 2} (hz : z ∈ Node.axis k) :
    SmoothLocus.At R (line (i.succAbove k)) (point (pivot i) z) 1 := by
  apply SmoothLocus.open_image (panel i).incl
  rw [preimage_line]
  exact Crossings.axis_smooth k z hz

theorem smooth_line (i : Ind) (hx : x ∈ line i) :
    x ∈ Reduction.regularPart R (line i) := by
  obtain ⟨j,hj⟩ := Equation.cover x
  have h : i ≠ j := fun e => (line_iff i).mp hx (e.symm ▸ hj)
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  have e := point_ratios (pivot j) hj
  apply SmoothLocus.regularPart_iff.mpr
  refine ⟨1,?_⟩
  have hz : ratios (pivot j) x ∈ Node.axis k := by
    rw [← preimage_line j k]
    change ProjectiveAtlas.point (pivot j) (ratios (pivot j) x) ∈ line _
    rwa [e]
  exact e ▸ smooth_line_local j k hz

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
