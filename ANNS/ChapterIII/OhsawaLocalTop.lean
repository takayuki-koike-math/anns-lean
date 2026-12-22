module

public import ANNS.ChapterIII.OhsawaUniformApproximation

/-! # ANNS III.2.194. The holomorphic chart function of a scalar top form. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3010000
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
    (g : Fundamental.Metric b) (v : ScalarHol A U n)

def localTop : H n → ℂ :=
  (readCoeff (fullIndex n) (emptyIndex n) (v.val.val (unitChart ha U) 0)).val

theorem localTop_analytic : AnalyticOnNhd ℂ (localTop ha v) (chartSet ha U) :=
  (Form.zero_iff v.val).mp v.property (unitChart ha U).val (unitChart ha U).property 0 (fullIndex n)

def localContinuous : C(↥(chartSet ha U),ℂ) :=
  ⟨fun z => localTop ha v z,continuousOn_iff_continuous_domRestrict.mp
    (localTop_analytic ha v).continuousOn⟩

def localMap : ScalarHol A U n →ₗ[ℂ] C(↥(chartSet ha U),ℂ) where
  toFun := localContinuous ha
  map_add' u w := by
    apply ContinuousMap.ext
    intro z
    exact congrArg (fun f : Scalar (chartSet ha U) => f.val z)
      (map_add (readCoeff (fullIndex n) (emptyIndex n))
        (u.val.val (unitChart ha U) 0) (w.val.val (unitChart ha U) 0))
  map_smul' c u := by
    apply ContinuousMap.ext
    intro z
    exact congrArg (fun f : Scalar (chartSet ha U) => f.val z)
      (map_smul (readCoeff (fullIndex n) (emptyIndex n)) c
        (u.val.val (unitChart ha U) 0))

theorem localTop_point (w : chartSet ha U) :
    localTop ha v w = (exteriorBasis n).coord (code (fullIndex n) (emptyIndex n))
      (readForm (oneFrame A U) v.val ⟨n,a⟩ ha (a.symm w)) := by
  let d := unitChart ha U
  have hw : a.symm w ∈ d.val.base := d.val.from_domain w.property
  rw [readForm,Form.point_eq _ d.val d.property hw,Display.atPoint]
  have e : d.val.e (a.symm w) = w.val := a.right_inv w.property.1
  rw [e]
  exact component_eval _ _ _

end ANNS.ChapterIII.Ohsawa

