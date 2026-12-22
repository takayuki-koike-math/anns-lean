module

public import ANNS.ChapterIII.PlaneCurveLines
public import ANNS.ChapterIII.FermatCubic

/-! # ANNS Exercise III.3. The Fermat family of every positive degree -/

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

namespace Diagonal
variable (d : ℕ)

def poly : Form := ∑ i : Ind, MvPolynomial.X i ^ d

theorem eval (v : H 3) : MvPolynomial.eval v (poly d) = ∑ i,v i ^ d := by
  simp [poly]

theorem ne_zero : poly d ≠ 0 := by
  intro e
  have h := eval d 1
  rw [e] at h
  norm_num [Fin.sum_univ_succ] at h

def form : Equation d :=
  ⟨poly d,MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => MvPolynomial.isHomogeneous_X_pow i d),
    ne_zero d⟩

def chart (z : H 2) := z 0 ^ d + z 1 ^ d + 1

theorem chart_eq (i : Ind) (z : H 2) :
    MvPolynomial.eval (normalizedVec i z) (form d).poly = chart d z := by
  have h : normalizedVec i z i = 1 := lead_vector (pivot i) z
  change MvPolynomial.eval (normalizedVec i z) (poly d) = _
  rw [eval,Fin.sum_univ_succAbove _ i,h,one_pow,Fin.sum_univ_two,vector_away,vector_away,add_comm]
  rfl

theorem derivative (z v : H 2) :
    fderiv ℂ (chart d) z v = d * z 0 ^ (d-1) * v 0 + d * z 1 ^ (d-1) * v 1 := by
  let L := fun j ↦ (ContinuousLinearMap.proj j : H 2 →L[ℂ] ℂ)
  have hd := (((L 0).hasFDerivAt.pow d).add ((L 1).hasFDerivAt.pow d)).add_const (1 : ℂ)
    (x := z)
  rw [show fderiv ℂ (chart d) z = _ from hd.fderiv,add_apply,
    smul_apply,smul_apply]
  simp [L,nsmul_eq_mul,smul_eq_mul]

theorem simple (hd : 1 ≤ d) (z : H 2) (hz : chart d z = 0) : fderiv ℂ (chart d) z ≠ 0 := by
  intro h
  have e := derivative d z z
  have he (x : ℂ) : (d:ℂ) * x ^ (d-1) * x = (d:ℂ) * x^d := by
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hd]
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [h,zero_apply,he,he,← mul_add] at e
  exact one_ne_zero (α:=ℂ) (by rw [chart,(mul_eq_zero.mp e.symm).resolve_left hn,zero_add] at hz
                               exact hz)

theorem cubic : (form 3).locus = Fermat.curve := by
  ext p
  induction p using Projectivization.ind with
  | h v hv =>
    rw [Equation.mk_mem,Fermat.mem_mk,form,eval]
    rfl

end Diagonal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
