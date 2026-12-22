module

public import ANNS.ChapterIII.UniformDirPatch

/-! # ANNS III.2.176. Vanishing of the real differential for a holomorphic function. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

theorem vanishes_deriv (hz : z ∈ (D.c i).target) (hh : A.Good F ((D.c i).symm z))
    (he : D.grad (fun x => (F x).re) ((D.c i).symm z) = 0) :
    deriv (F ∘ (D.c i).symm) z = 0 := by
  have e := jacobian hz hh
  rw [he,norm_zero,zero_pow (by decide),mul_zero] at e
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp e.symm)

theorem local_const (h : ∀ᶠ y in 𝓝 x,A.Good F y)
    (he : ∀ᶠ y in 𝓝 x,D.grad (fun x => (F x).re) y = 0) : F =ᶠ[𝓝 x] fun _ => F x := by
  let e := D.c x
  have hx := D.center x
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (e.open_target.mem_nhds (e.map_source hx)) ((e.tendsto_symm hx).eventually (h.and he)))
  have hd : DifferentiableOn ℂ (F ∘ e.symm) (ball (e x) r) := by
    intro y hy
    have hg := (good_chart_iff (e.map_target (hb hy).1)).mp (hb hy).2.1
    rw [e.right_inv (hb hy).1] at hg
    exact hg.differentiableAt.differentiableWithinAt
  have hz (y : ℂ) (hy : y ∈ ball (e x) r) :
      fderivWithin ℂ (F ∘ e.symm) (ball (e x) r) y = 0 := by
    rw [fderivWithin_of_isOpen isOpen_ball hy]
    apply ContinuousLinearMap.ext
    intro a
    rw [fderiv_eq_smul_deriv,vanishes_deriv (hb hy).1 (hb hy).2.1 (hb hy).2.2,smul_zero]
    rfl
  filter_upwards [(e.continuousAt hx).eventually (ball_mem_nhds (e x) hr),
    e.eventually_left_inverse hx] with y hy hleft
  simpa only [comp_apply,hleft,e.left_inv hx] using
    (convex_ball _ _).is_const_of_fderivWithin_eq_zero hd hz hy (mem_ball_self hr)

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

theorem constant_ae (ho : IsOpen S) (ha : ∀ x ∈ S,A.Good F x)
    (he : D.grad (fun x => (F x).re) =ᵐ[D.μ.restrict S] 0) (hx : x ∈ S) :
    F =ᶠ[𝓝 x] fun _ => F x := by
  have hc : ContinuousOn (fun y => ‖D.grad (fun x => (F x).re) y‖) S :=
    fun z hz => (cont_length ((ho.eventually_mem hz).mono fun y hy =>
      (D.analytic (ha _ hy)).re)).continuousWithinAt
  have h : (fun y => ‖D.grad (fun x => (F x).re) y‖) =ᵐ[D.μ.restrict S] fun _ => (0:ℝ) := by
    filter_upwards [he] with y hy
    simp [hy]
  have hh := Measure.eqOn_of_ae_eq h hc continuousOn_const
    (show S ⊆ closure (interior S) from by rw [ho.interior_eq]; exact subset_closure)
  exact local_const ((ho.eventually_mem hx).mono ha) ((ho.eventually_mem hx).mono
    fun y hy => norm_eq_zero.mp (hh hy))

end Surface

end ANNS.ChapterIII.Uniformization
