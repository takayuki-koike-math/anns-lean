module

public import ANNS.ChapterIII.OhsawaTopSolvability

/-! # ANNS III.2.193. Identifying the sum of all curvature eigenvalues with the trace of G⁻¹R. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2410000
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
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)] {P : Presentation A V 1}
variable {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
variable {c : ℝ} {κ : X → ℝ} {K : Set X}
open scoped Matrix
variable {G R : OneOne.Mat n}

def traceForm (G R : OneOne.Mat n) : ℝ := (Matrix.trace (G⁻¹ * R)).re

theorem coframe_trace (d : Coframe G R) :
    traceForm G R = ∑ i, d.γ i := by
  have u := d.unit
  have w := d.spectrum
  rw [OneOne.pull,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    ← Matrix.mul_assoc] at u w
  have t : G⁻¹ = (d.Bᴴ)ᵀ * d.Bᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.mul_assoc]
    exact mul_eq_one_comm.mp u
  rw [traceForm,t,← Matrix.trace_mul_cycle d.Bᵀ R (d.Bᴴ)ᵀ,w,
    Bidegree.FiberHodge.diag,Matrix.trace_diagonal,← Complex.ofReal_sum,
    Complex.ofReal_re]

theorem eigen_trace (hg : G.PosDef) (hr : R.IsHermitian) :
    (∑ i, eigen hg hr i) = traceForm G R := by
  rw [coframe_trace (increasingFrame hg hr),increasing_values]

theorem display_trace (a : P.Display) (z : a.domain) :
    (∑ i, displayEigen g h a z i) =
      traceForm ((a.baseMetric g).m z) (curvatureMatrix h a z) :=
  eigen_trace _ _

theorem gamma_trace (x : X) :
    gammaSum g h (le_refl n) x = traceForm (g.val x) (centralCurvature h b x) := by
  have e : gammaSum g h (le_refl n) x =
      ∑ i : Fin n, displayEigen g h (Metric.center P b x).val (atCenter P b x) i := by
    unfold gammaSum firstSum
    exact Finset.sum_congr rfl fun i _ => eigenvalue_center g h x i
  refine e.trans ((display_trace g h _ (atCenter P b x)).trans ?_)
  rw [center_base g P x]
  rfl

end ANNS.ChapterIII.Ohsawa

