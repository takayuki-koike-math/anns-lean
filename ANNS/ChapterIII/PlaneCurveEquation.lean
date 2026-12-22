module

public import ANNS.ChapterIII.PlaneCurveK
public import ANNS.ChapterIII.ProjectiveConnected
public import ANNS.ChapterIII.ChowProjective
public import ANNS.ChapterIII.ProjectivePointLine
public import ANNS.ChapterIII.LineSectionClass

/-! # ANNS Exercise III.3. Homogeneous equations and their dehomogenizations -/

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

abbrev R := (standard 2).object
abbrev Form := MvPolynomial Ind ℂ
abbrev hyperplane := Line.dual taut
abbrev hpClass := Line.cl hyperplane

local instance countable : SecondCountableTopology Plane := ProjectiveAtlas.countable

theorem manifold : IsComplexManifold R := (standard 2).manifold
theorem connects : ConnectedSpace R.space := standard_connected 2

structure Equation (d : ℕ) where
  poly : Form
  homogeneous : poly.IsHomogeneous d
  nonzero : poly ≠ 0

variable {d : ℕ}

theorem analytic_eval (p : Form) (v : H 3) :
    AnalyticAt ℂ (fun u : H 3 => MvPolynomial.eval u p) v := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin 3 => ℂ) j).analyticAt _)

namespace Equation

variable (f : Equation d)

def coeff (i : Ind) (x : Plane) := MvPolynomial.eval (normalized (lead (pivot i)) x) f.poly

theorem coeff_good (hi : x ∈ windows i) : (standard 2).Good (f.coeff i) x :=
  (Tautological.good_normalized (basis 2) (pivot i) hi).postcomp (analytic_eval f.poly _)

def localValue (i : Ind) : Sections R.space (windows i) :=
  Atlas.ofGood (standard 2) _ (f.coeff i) (fun _ hi => f.coeff_good hi)

theorem coeff_mk {v : H 3} (h : v ≠ 0) (i : Ind) :
    f.coeff i (Projectivization.mk ℂ v h) = (v i)⁻¹ ^ d * MvPolynomial.eval v f.poly := by
  rw [coeff,normalized_mk,f.homogeneous.eval_smul]
  rfl

theorem coeff_change (hi : x ∈ windows i) (hj : x ∈ windows j) :
    f.coeff i x = (hyperplane.data.transition (pivot i) (pivot j) x).val 0 0 ^ d *
      f.coeff j x := by
  have e := Presentation.Dual.transpose taut.data (i:=pivot i) (j:=pivot j) hi hj
  rw [e,Matrix.transpose_apply,Tautological.transition (basis 2) hi hj]
  have t := congrArg Subtype.val (Tautological.generator_change (e:=pivot i) (d:=pivot j) hj)
  change normalized (lead (pivot i)) x =
    lead (pivot j) (Tautological.generator (pivot i) x).val • normalized (lead (pivot j)) x at t
  rw [coeff,t,f.homogeneous.eval_smul]
  rfl

end Equation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
