module

public import ANNS.ChapterIII.OhsawaSmoothTop

/-! # ANNS III.2.196. Fibrewise realization of a smooth form by a test fixed at each point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2560000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {Ω : Opens (H n)}
open LocalDolbeault
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H 1) V)]
variable {P : Presentation A V 1}
open ANNS.NonnegativeCohomology Dolbeault
variable [SigmaCompactSpace X] [T2Space X] {b : A.Pure n}
variable [MeasurableSpace X] [BorelSpace X]
variable (g : Fundamental.Metric b) (h : P.Metric)
open DisplayProbe Positivity TensorProduct
variable {φ : X → ℝ} {v : P.Form ⊤ p q}
local notation "ι₀" => P.asMixed ⊤ p q

def atPointCut (P : Presentation A V 1) (b : A.Pure n) (x : X) : Cutoff P :=
  (Nadel.cutoff_on P b (isCompact_singleton (x := x))).choose

omit [MeasurableSpace X] [BorelSpace X] in
theorem atPointCut_one (P : Presentation A V 1) (b : A.Pure n) (x : X) :
    ((atPointCut P b x).val x : ℂ) = 1 :=
  (Nadel.cutoff_on P b (isCompact_singleton (x := x))).choose_spec x (mem_singleton x)

def localTest (b : A.Pure n) (v : P.Form ⊤ p q) (x : X) : Tests P p q := by
  let c := atPointCut P b x
  refine ⟨c.smooth.form.wedge (ι₀ v),?_,compact_multiple c.smooth c.compact (ι₀ v)⟩
  intro a ha i
  have ht := Bidegree.WithFrame.Connection.wedge_degree
    (scalar_degree (c.smooth.read ⟨a,ha⟩)) (v.property.2 a ha i)
  simp only [zero_add] at ht
  exact ht

omit [MeasurableSpace X] [BorelSpace X] in
theorem localTest_values (b : A.Pure n) (v : P.Form ⊤ p q) (a : P.Inside ⊤) (z : a.val.domain) :
    values (localTest b v (a.val.e.symm z)).val a z = values (ι₀ v) a z := by
  change values ((atPointCut P b (a.val.e.symm z)).smooth.form.wedge (ι₀ v)) a z = _
  rw [multiple_values,atPointCut_one,one_smul]

def smoothField (v : P.Form ⊤ p q) (x : X) : Fibre g h p q x :=
  atFibre g h p q x (localTest b v x)

omit [MeasurableSpace X] [BorelSpace X] in
theorem smoothField_norm (v : P.Form ⊤ p q) (x : X) :
    ‖smoothField g h v x‖ ^ 2 = (point g h (ι₀ v) (ι₀ v) x).re := by
  rw [smoothField,atFibre_norm_sq]
  let c := atPointCut P b x
  change (point g h (c.smooth.form.wedge (ι₀ v)) (c.smooth.form.wedge (ι₀ v)) x).re = _
  rw [point_multiple,point_multiple',show (c.val x : ℂ) = 1 from atPointCut_one P b x,
    map_one,one_mul,one_mul]

end ANNS.ChapterIII.Ohsawa.ClosedRange
