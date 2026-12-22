module

public import ANNS.ChapterIII.AdjunctionTensor
public import ANNS.ChapterIII.PivotAxis

/-! # ANNS Exercise III.3. Powers of multiplicative transition data on a common cover -/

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

theorem read_pow {T : Opens X} (s : S A.units.obj T) (x : T) (d : ℕ) :
    readUnit (A:=A) (d • s) x = readUnit (A:=A) s x ^ d := by
  induction d with
  | zero => rw [zero_smul,pow_zero]; rfl
  | succ d ih =>
    rw [succ_nsmul,pow_succ,← ih]
    rfl

theorem closed_power (s : Comparison.A A.units W 1) (h : d A.units W 1 s = 0) (k : ℕ) :
    d A.units W 1 (k • s) = 0 := by rw [map_nsmul,h,smul_zero]

theorem class_power (s : Comparison.A A.units W 1) (h : d A.units W 1 s = 0) (k : ℕ) :
    Comparison.cl _ (closed_power s h k) = k • Comparison.cl _ h := by
  induction k with
  | zero =>
    have e := cl_add _ _ (closed_power s h 0) (closed_power s h 0)
    simpa using e
  | succ k ih =>
    conv_rhs => rw [succ_nsmul,← ih]
    refine Eq.trans ?_ (cl_add _ _ (closed_power s h k) h)
    congr 1
    exact succ_nsmul s k

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
