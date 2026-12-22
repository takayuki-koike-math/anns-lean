module

public import ANNS.ChapterIII.OhsawaBall
public import ANNS.ChapterIII.NadelTopCoefficient

/-! # ANNS III.2.194. Reading scalar top forms on an open set and exact cancellation of the base determinant. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3020000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
open Metric Positivity
open scoped ENNReal
open DisplayProbe
local notation "I₀" => HolBundle.Line.trivial A
variable {a : OpenPartialHomeomorph X (H n)} (ha : A.Admits ⟨n,a⟩)
    (g : Fundamental.Metric b) (v : Tests (HolBundle.Line.trivial A).data n 0)

abbrev unitChart (W : Opens X) : (I₀).data.Inside W :=
  inFrame (oneFrame A W) ⟨n,a⟩ ha

abbrev testChart (W : Opens X) : (I₀).data.Inside ⊤ :=
  ⟨(unitChart ha W).val,le_top⟩

abbrev chartSet (W : Opens X) : Opens (H n) := (testChart ha W).val.domain

def topCoeff (W : Opens X) : H n → ℂ :=
  (readCoeff (fullIndex n) (emptyIndex n) (v.val.val (testChart ha W) 0)).val

theorem topCoeff_analytic (e : (I₀).data.dbar W n 0 (onOpen W (testAsForm v)) = 0) :
    AnalyticOnNhd ℂ (topCoeff ha v W) (chartSet ha W) :=
  (Form.zero_iff _).mp e (unitChart ha W).val (unitChart ha W).property 0 (fullIndex n)

theorem topCoeff_read (w : chartSet ha W) :
    topCoeff ha v W w = coord (canonicalSlot n) (values v.val (testChart ha W) w) :=
  component_eval _ ((exteriorBasis _).coord (code (fullIndex n) (emptyIndex n))) _

theorem canonical_test (d : (I₀).data.Inside ⊤) (u : Tests (I₀).data d.val.dim 0)
    (w : d.val.domain) (hw : (unitMetric A).weight d.val (d.val.e.symm w) = 0) :
    (baseEntries g d.val.e w).det.re * normSq g (unitMetric A) u (d.val.e.symm w) =
      ‖coord (canonicalSlot d.val.dim) (values u.val d w)‖ ^ 2 := by
  have e := canonical_coefficient g (unitMetric A) d w
    (atFibre g (unitMetric A) d.val.dim 0 (d.val.e.symm w) u)
  rw [atFibre_norm_sq,coefficientAt_apply,hw,neg_zero,Real.exp_zero,mul_one] at e
  exact e

theorem topCoeff_density (w : chartSet ha W) :
    factor g a w * normSq g (unitMetric A) v (a.symm w.val) =
      2 ^ n * ‖topCoeff ha v W w‖ ^ 2 := by
  let d := testChart ha W
  have z : a.symm w.val ∈ W := w.property.2.2
  have hw : (unitMetric A).weight d.val (a.symm w.val) = 0 := by
    change -Real.log (size (I₀) (unitMetric A) (oneFrame A W) (a.symm w.val)) = 0
    rw [size_one A z,Real.log_one,neg_zero]
  have e := canonical_test g d v w hw
  rw [topCoeff_read,factor,mul_assoc]
  exact congrArg ((2 : ℝ) ^ n * ·) e

end ANNS.ChapterIII.Ohsawa


