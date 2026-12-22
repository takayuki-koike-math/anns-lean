module

public import ANNS.ChapterIII.AnalyticArcSubmean
public import ANNS.ChapterIII.LogOfSquares

/-! # ANNS III.2.90. A logarithmic pole with a strictly subharmonic quadratic term prevents a maximum on a punctured disk. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Maximum

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent ComplexGeometry

variable {n m : ℕ} {U : Set (H n)} {f : H n → WithBot ℝ} {G : H n → ℝ}
    {D : Set ℂ} {z : ℂ} {ε r : ℝ} {γ : ℂ → H n}

open InnerProductSpace

def barrier (t : ℂ) : ℝ := Real.log (‖t‖ ^ 2) + ‖t‖ ^ 2

theorem barrier_unit (hz : ‖z‖ = 1) : barrier z = 1 := by simp [barrier,hz]

theorem barrier_mean (hz : z ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), CircleIntegrable barrier z r ∧
      circleAverage barrier z r = barrier z + r ^ 2 := by
  let ℓ : ℂ → ℝ := fun t ↦ Real.log (‖t‖ ^ 2)
  let q : ℂ → ℝ := fun t ↦ ‖t‖ ^ 2
  have h : HarmonicAt ℓ z := logSq_harmonic (f := id) analyticAt_id hz
  filter_upwards [small_discs h.eventually] with r hr
  have hm : HarmonicOnNhd ℓ (closedBall z |r|) := by
    rw [abs_of_pos hr.1]
    exact fun _ hx ↦ hr.2 hx
  have hc : ContinuousOn ℓ (sphere z |r|) := fun _ hx ↦
    (hm _ (sphere_subset_closedBall hx)).1.continuousAt.continuousWithinAt
  have hi := hc.circleIntegrable'
  have hi' : CircleIntegrable q z r := (continuous_norm.pow 2).continuousOn.circleIntegrable'
  refine ⟨hi.add hi',?_⟩
  change circleAverage (ℓ + q) z r = ℓ z + ‖z‖ ^ 2 + r ^ 2
  rw [circleAverage_add hi hi',hm.circleAverage_eq]
  unfold q
  rw [circle_norm,add_assoc]

theorem no_peak (hu : IsOpen U) (hc : ContinuousOn G U)
    (hp : Psh U (Plane.ofReal G)) (ha : AnalyticAt ℂ γ z) (hx : γ z ∈ U)
    (hz : z ≠ 0) (he : 0 < ε) : ¬ IsLocalMax ((G ∘ γ) + ε • barrier) z := by
  intro hm
  obtain ⟨r,⟨hr,hs⟩,⟨hi,ha'⟩,hi',hb⟩ := ((small_discs
    (show {t | ((G ∘ γ) + ε • barrier) t ≤ ((G ∘ γ) + ε • barrier) z} ∈ 𝓝 z
      from hm)).and ((arc_mean hu hc hp ha hx).and (barrier_mean hz))).exists
  have ht : CircleIntegrable (ε • barrier) z r := hi'.smul ε
  have hh := circleAverage_mono (hi.add ht)
    (circleIntegrable_const (((G ∘ γ) + ε • barrier) z) z r)
    (fun t h ↦ hs (sphere_subset_closedBall (show t ∈ sphere z r by rwa [abs_of_pos hr] at h)))
  rw [circleAverage_add hi ht,circleAverage_const,circleAverage_smul,hb,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul,Function.comp_apply] at hh
  linarith [mul_pos he (sq_pos_of_pos hr)]

end ANNS.ChapterIII.Plurisubharmonic.Maximum
