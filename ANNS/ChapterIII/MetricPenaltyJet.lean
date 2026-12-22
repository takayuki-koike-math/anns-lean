module

public import ANNS.ChapterIII.MetricOrderPull

/-! # ANNS III.2.113. The boundary penalty has zero Levi matrix at every zero, and a uniform local bound. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexTangent Filter Set Function Atlas HolBundle HolBundle.Presentation Bundle
open Plurisubharmonic Plurisubharmonic.Representation Plurisubharmonic.Mollifier
open MeasureTheory _root_.Metric
open scoped Topology Manifold ContDiff Classical ComplexOrder ComplexConjugate

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {L : Presentation A V 1}
    {x y : X} {n : ℕ}
open HolBundle.Presentation.Hodge
open OneOne Bidegree.FiberHodge KodairaEmbedding Hypersurface Levi
open scoped Matrix
variable {m : ℕ} {G R S : OneOne.Mat n} {c d : ℝ}
variable {b : A.Pure n} (g : Fundamental.Metric b) (h : L.Metric) {ε : X → ℝ}
open Plurisubharmonic.Chain
variable {k : ℕ}

theorem fourth_zero {f : H n → ℝ} {z : H n}
    (hf : ContDiffAt ℝ 2 f z) (hz : f z = 0) :
    Strict.matrix (fun y => (f y)^4) z = 0 := by
  let p := fun t : ℝ => t^4
  have h : deriv p = fun t => 4 * t^3 := by
    funext t
    unfold p
    rw [deriv_fun_pow (f := fun t : ℝ => t) (differentiableAt_id) _]
    norm_num
  change Strict.matrix (p ∘ f) z = _
  rw [scalar_matrix hf (show ContDiffAt ℝ 2 p (f z) by unfold p; fun_prop),h,hz]
  rw [deriv_const_mul _ (by fun_prop),deriv_fun_pow (f := fun t : ℝ => t)
    (differentiableAt_id) _]
  norm_num

namespace Assembly

variable {s : L.SingularMetric} (a : Assembly s)
variable (i : WeightChart L) (u : L.Display)

theorem zero_jet (hx : a.penalty i x = 0) (hu : x ∈ u.base) :
    Strict.matrix (a.penalty i ∘ u.e.symm) (u.e x) = 0 := by
  let f := a.gap i ∘ u.e.symm
  have hf : ContDiffAt ℝ 2 f (u.e x) :=
    (a.smoothGap i u _ (u.to_domain hu)).of_le (by simp)
  have he : f (u.e x) = 0 := by
    unfold f
    rw [Function.comp_apply,u.e.left_inv (u.source hu)]
    exact a.penalty_zero_iff i |>.mp hx
  change Strict.matrix ((a.B i + 4) • (fun y => (f y)^4)) (u.e x) = 0
  rw [Strict.matrix_smul (hf.pow _),fourth_zero hf he,smul_zero]

def minusJet (z : H u.dim) := -Strict.matrix (a.penalty i ∘ u.e.symm) z

theorem jet_continuous : ContinuousOn (a.minusJet i u) u.domain := by
  intro z hz
  exact (Levi.hessian_continuous (smooth_lift
    ((a.penalty_smooth i u hz).of_le (by simp)))).neg.continuousWithinAt

theorem jet_hermitian (z : H u.dim) (hz : z ∈ u.domain) :
    (a.minusJet i u z).IsHermitian :=
  (Plurisubharmonic.hermitian ((a.penalty_smooth i u hz).of_le (by simp))).neg

theorem jet_bound (hx : x ∈ u.base) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, (a.minusJet i u (u.e y) -
      (C : ℂ) • (u.baseMetric g).m (u.e y)).PosSemidef := by
  have hz := u.to_domain hx
  obtain ⟨C,hC⟩ := some_lower ((u.baseMetric g).pos _ hz) (a.jet_hermitian i u _ hz)
  have ht := stable_on u.domain.isOpen (base_continuous g u) (a.jet_continuous i u)
    (u.baseMetric g).pos (a.jet_hermitian i u) hz hC (sub_one_lt C)
  exact ⟨C-1,(u.e.continuousAt (u.source hx)).eventually ht⟩

end Assembly

end ANNS.ChapterIII.MetricRegularization

