module

public import ANNS.ChapterIII.OhsawaTrace
public import ANNS.ChapterIII.StrictMatrix

/-! # ANNS III.2.193. Bounded scalar potentials, metric normalization, and the trace of the complex Hessian. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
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
open Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
open Wirtinger
local notation "L" => ProductBundle.bundle A 1
variable {M : ℝ} (b : A.Pure n) (d : A.RealCOn ∞ ψ univ)

def traceLevi {b : A.Pure n} (g : Fundamental.Metric b) (ψ : X → ℝ) (x : X) : ℝ :=
  traceForm (g.val x) (levi b ψ x)

theorem const_smooth (A : Atlas X) (a : ℝ) :
    A.RealCOn ∞ (fun _ => a) univ := by
  intro x _
  change ContDiffAt ℝ ∞ (fun _ => a) ((A.chart x).e x)
  exact contDiffAt_const

def flatLine : (L).Metric := weightedMetric b (const_smooth A 0)

theorem flat_length (x : X) (hy : y ∈ (standard b x).base) :
    (flatLine b).lengthSq (standard b x) y = 1 := by
  rw [flatLine,weighted_length _ _ _ hy,neg_zero,Real.exp_zero]

theorem weighted_ratio (x : X) :
    (flatLine b).ratio (weightedMetric b d) x = Real.exp (-ψ x) := by
  have h := Metric.center_mem L b x
  rw [Metric.ratio_apply _ _ (standard b x) h,weighted_length _ _ _ h,
    flat_length _ _ h,div_one]

theorem flat_ratio (x : X) :
    (weightedMetric b d).ratio (flatLine b) x = Real.exp (ψ x) := by
  have h := Metric.center_mem L b x
  rw [Metric.ratio_apply _ _ (standard b x) h,weighted_length _ _ _ h,
    flat_length _ _ h,Real.exp_neg,one_div,inv_inv]

theorem constant_matrix (a : ℝ) (z : H n) :
    matrix (fun _ => a) z = 0 := by
  ext i j : 1
  rw [Strict.matrix,Levi.hessian_apply]
  rw [show Hypersurface.lift (n:=n) (fun _ => a) = fun _ => (a:ℂ) from rfl]
  simp [D,Db]

include d in
theorem add_const_smooth (a : ℝ) : A.RealCOn ∞ (fun x => ψ x + a) univ := by
  intro x hx
  have h : ContDiffAt ℝ ∞ (ψ ∘ (A.chart x).e.symm) ((A.chart x).e x) := d x hx
  exact h.add (contDiffAt_const (c:=a))

include d in
theorem levi_shift (a : ℝ) (x : X) :
    levi b (fun y => ψ y + a) x = levi b ψ x := by
  have e : ContDiffAt ℝ 2 (ψ ∘ (b.coord x).symm) (b.coord x x) :=
    ((Atlas.realC_iff (b.admitted x) (b.mem x)).mp (d x trivial)).of_le (by simp)
  exact (matrix_add e (contDiffAt_const (c:=a))).trans
    (by rw [constant_matrix,add_zero];rfl)

theorem weighted_trace {b : A.Pure n} (g : Fundamental.Metric b) (x : X) :
    gammaSum g (weightedMetric b d) (le_refl n) x = traceLevi g ψ x := by
  rw [gamma_trace,weighted_curvature,traceLevi]

end ANNS.ChapterIII.Ohsawa



