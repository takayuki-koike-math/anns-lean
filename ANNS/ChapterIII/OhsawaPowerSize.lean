module

public import ANNS.ChapterIII.OhsawaPowerFrame

/-! # ANNS III.2.194. The metric cost of transporting forms to positive powers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2370000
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
variable {L N R : HolBundle.Object A 1} (F : L.data.Frame U) (G : N.data.Frame U)
local notation "I₀" => HolBundle.Line.trivial A
local notation "E" => HolBundle.Line.power L

variable [T2Space X] [ParacompactSpace X] (h : L.data.Metric) (k : N.data.Metric)

theorem size_product (hx : x ∈ U) :
    size (HolBundle.Line.tensor L N) (productMetric L N h k) (productFrame F G) x =
      size L h F x * size N k G x := by
  let a := (inFrame F (A.chart x) (A.admits_chart x)).val
  let d := (inFrame G (A.chart x) (A.admits_chart x)).val
  have ha : x ∈ a.base := ⟨A.mem x,hx⟩
  have hd : x ∈ d.base := ⟨A.mem x,hx⟩
  let m := productMetric L N h k
  have e : m.weight (combined L N a d) x = h.weight a x + k.weight d x :=
    product_weight L N a d h k _ ha hd
  have f : size (HolBundle.Line.tensor L N) m (productFrame F G) x =
      m.lengthSq (combined L N a d) x := by
    unfold size Metric.lengthSq
    rw [product_write F G hx,combined_basis L N a d ha hd]
    rfl
  change -Real.log (m.lengthSq (combined L N a d) x) =
    -Real.log (size L h F x) + -Real.log (size N k G x) at e
  rw [← f,← neg_add,← Real.log_mul (size_pos L h F hx).ne' (size_pos N k G hx).ne',
    neg_inj] at e
  have g := congrArg Real.exp e
  rwa [Real.exp_log (size_pos _ m (productFrame F G) hx),
    Real.exp_log (mul_pos (size_pos _ h F hx) (size_pos _ k G hx))] at g

theorem size_power (j : ℕ) (hx : x ∈ U) :
    size (E j) (powerMetric L h j) (powerFrame F j) x = size L h F x ^ j := by
  induction j with
  | zero =>
    rw [pow_zero]
    exact size_one A hx
  | succ j ih =>
    exact (size_product (powerFrame F j) F (powerMetric L h j) h hx).trans
      (by rw [ih,pow_succ])

end ANNS.ChapterIII.Ohsawa
