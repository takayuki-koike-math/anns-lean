module

public import ANNS.ChapterIII.PlaneCurveCriterion

/-! # ANNS Exercise III.3. An affine polynomial derivative suffices, in each of the three standard charts -/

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

open Integration CurveIndex Intersection Weil

namespace Equation
variable (f : Equation d)

/-- The polynomial with the i-th homogeneous coordinate set to one. -/
def affinePoly (i : Ind) (z : H 2) : ℂ := MvPolynomial.eval (normalizedVec i z) f.poly

theorem affine_eq (i : Ind) : f.coeff i ∘ point (pivot i) = f.affinePoly i := by
  funext z
  rw [comp_apply,coeff,ProjectiveAtlas.point,normalized_mk,lead_vector,inv_one,one_smul]
  rfl

def Simple : Prop := ∀ (i : Ind) (z : H 2), f.affinePoly i z = 0 →
  fderiv ℂ (f.affinePoly i) z ≠ 0

theorem jacobian (hs : f.Simple) : f.Jacobian := by
  intro x hx
  let i := (ProjectiveAtlas.cover (basis 2) x).choose
  have hi : x ∈ windows i := (ProjectiveAtlas.cover (basis 2) x).choose_spec
  refine ⟨i,hi,?_⟩
  let z := ratios (pivot i) x
  change fderiv ℂ (f.coeff i ∘ point (pivot i)) z ≠ 0
  rw [f.affine_eq]
  apply hs
  rw [← f.affine_eq,comp_apply,point_ratios (pivot i) hi]
  exact (f.mem_iff hi).mp hx

theorem simple_reduced (hs : f.Simple) : Intersection.Reduced f.weil :=
  f.reduced_of_jacobian (f.jacobian hs)

theorem simple_smooth (hs : f.Simple) : f.Nonsingular :=
  f.nonsingular_of_jacobian (f.jacobian hs)

abbrev smoothAtlas (hs : f.Simple) := f.riemann (f.simple_reduced hs) (f.simple_smooth hs)

theorem genus_simple (hd : 1 ≤ d) (hs : f.Simple) : genus (f.smoothAtlas hs) = (d-1)*(d-2)/2 :=
  f.genus_locus hd _ _


end Equation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
