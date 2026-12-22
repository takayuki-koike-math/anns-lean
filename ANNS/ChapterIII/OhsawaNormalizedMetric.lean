module

public import ANNS.ChapterIII.OhsawaPower
public import ANNS.ChapterIII.OhsawaPlateau

/-! # ANNS III.2.194. A smooth metric with unit norm over a prescribed compact subset of the complement. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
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
variable (L : HolBundle.Object A 1) (h : L.data.Metric) (g : Fundamental.Metric b)
open ComplexGeometry.AnalyticGeometry.Exhaustion
open Plurisubharmonic.PotentialCurrent
variable (F : L.data.Frame U) {a : ℝ} {s : X → ℝ}

def size (x : X) : ℝ :=
  (h.form x (F.write x (Pi.single 0 1)) (F.write x (Pi.single 0 1))).re

theorem size_pos (hx : x ∈ U) : 0 < size L h F x := by
  let a := L.data.display (A.chart x) (A.admits_chart x) F
  exact h.lengthSq_pos a ⟨A.mem x,hx⟩

theorem size_smooth : A.RealCOn ∞ (size L h F) U := by
  intro x hx
  let a := L.data.display (A.chart x) (A.admits_chart x) F
  have hx' : x ∈ a.base := ⟨A.mem x,hx⟩
  exact (h.smooth_lengthSq a).contDiffAt (a.domain.isOpen.mem_nhds (a.to_domain hx'))

theorem curvature_in_frame (b : A.Pure n) (hx : x ∈ U) :
    centralCurvature h b x = levi b (fun z => -Real.log (size L h F z)) x :=
  central_in L h b F hx

def upper (a : ℝ) (s : X → ℝ) : X → ℝ := upperLog kernel a ∘ s

theorem smooth_upper (a : ℝ) (d : A.RealCOn ∞ s univ) :
    A.RealCOn ∞ (upper a s) univ :=
  fun x hx => (upper_smooth kernel a).contDiffAt.comp _ (show ContDiffAt ℝ ∞
    (s ∘ (A.chart x).e.symm) ((A.chart x).e x) from d x hx)

def normalize (a : ℝ) (d : A.RealCOn ∞ s univ) :=
  LineWeights.shift h (smooth_upper a d)

variable (d : A.RealCOn ∞ s univ) (e : EqOn s (size L h F) U)

theorem size_normalize (a : ℝ) (x : X) :
    size L (normalize L h a d) F x = Real.exp (-upperLog kernel a (s x)) * size L h F x := by
  unfold size normalize
  rw [LineWeights.shift_pair,Complex.re_ofReal_mul]
  rfl

include e in
theorem size_unit (p : 0 < a) (hx : x ∈ U) (v : a/2 ≤ s x) :
    size L (normalize L h a d) F x = 1 := by
  rw [size_normalize,← e hx,upper_unit p v]

include e in
theorem size_small (a : ℝ) (hx : x ∈ U) (v : s x < Real.exp (threshold a - 3)) :
    size L (normalize L h a d) F x < 1 := by
  rw [size_normalize,← e hx]
  exact upper_contract v

theorem levi_const (b : A.Pure n) (x : X) (c : ℝ) :
    levi b (fun _ => c) x = 0 := by
  apply Levi.hessian_zero_of_Db
  filter_upwards with y
  intro i
  change Wirtinger.Db (fun _ : H n => (c : ℂ)) y (OneOne.e i) = 0
  simp [Wirtinger.Db]

theorem levi_near (b : A.Pure n) {t : X → ℝ} (he : s =ᶠ[𝓝 x] t) :
    levi b s x = levi b t x :=
  same_hessian ((b.coord x).tendsto_symm (b.mem x) |>.eventually he)

theorem unchanged (b : A.Pure n) (a : ℝ) (v : s x < Real.exp (threshold a - 3)) :
    centralCurvature (normalize L h a d) b x = centralCurvature h b x := by
  have j : upper a s =ᶠ[𝓝 x] fun _ => threshold a := by
    filter_upwards [(d x trivial).continuousAt.eventually (gt_mem_nhds v)] with y hy
    exact upper_small _ a hy
  rw [normalize,central_shift]
  change _ + levi b (upper a s) x = _
  rw [levi_near b j,levi_const,add_zero]

end ANNS.ChapterIII.Ohsawa

