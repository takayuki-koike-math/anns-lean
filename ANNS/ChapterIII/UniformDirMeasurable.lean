module

public import ANNS.ChapterIII.UniformDirGradient

/-! # ANNS III.2.176. Borel measurability and the continuous intrinsic gradient length. -/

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : X → ℝ} {h : ℝ → ℝ} {l : X → E}


theorem cont_local (hi : x ∈ (D.c i).source) (hu : D.C u x) :
    ContinuousAt (D.localGrad i u) x :=
  (Planar.cont_grad (hu.read hi)).continuousAt.comp ((D.c i).continuousAt hi)

theorem cont_scale (hi : x ∈ (D.c i).source) : ContinuousAt (D.scale i) x :=
  (((D.smooth i).continuousOn.continuousAt ((D.c i).open_target.mem_nhds
    ((D.c i).map_source hi))).comp ((D.c i).continuousAt hi)).sqrt

theorem length_eq (hi : x ∈ (D.c i).source) (hu : D.C u x) :
    ‖D.grad u x‖ = ‖D.localGrad i u x‖ / D.scale i x := by
  have h : D.scale i x * ‖D.frame i x‖ = 1 := by
    have k : (D.scale i x * ‖D.frame i x‖) ^ 2 = 1 ^ 2 := by
      rw [mul_pow,scale_sq hi,frame_sq hi,one_pow]
    exact (sq_eq_sq₀ (mul_nonneg (scale_pos hi).le (norm_nonneg _)) zero_le_one).mp k
  rw [grad_eq hi hu,norm_mul,eq_div_iff (scale_pos hi).ne',mul_comm _ (D.scale i x),← mul_assoc,h,
    one_mul]

theorem cont_length (hu : ∀ᶠ y in 𝓝 x,D.C u y) :
    ContinuousAt (fun y => ‖D.grad u y‖) x := by
  have h := D.center x
  apply ((cont_local h hu.self_of_nhds).norm.div (cont_scale h) (scale_pos h).ne').congr_of_eventuallyEq
  filter_upwards [(D.c x).open_source.mem_nhds h,hu] with y hy hcy
  exact length_eq hy hcy

variable [MeasurableSpace X] [BorelSpace X]

theorem measurable_indicator {g : X → ℂ} (hS : MeasurableSet S) (hg : ContinuousOn g S) :
    Measurable (S.indicator g) := by
  apply measurable_of_restrict_of_restrict_compl hS
  · rw [show S.domRestrict (S.indicator g) = S.domRestrict g from
      funext fun y => indicator_of_mem y.property g]
    exact (continuousOn_iff_continuous_domRestrict.mp hg).measurable
  · rw [show Sᶜ.domRestrict (S.indicator g) = fun _ => 0 from
      funext fun y => indicator_of_notMem y.property g]
    exact measurable_const

theorem grad_on (hS : MeasurableSet S) (hu : ∀ x ∈ S,D.C u x) :
    Measurable (S.indicator (D.grad u)) := by
  let e := fun n : ℕ => S ∩ (D.c (D.a n)).source
  let f := fun n : ℕ => (e n).indicator
    (fun y => D.localGrad (D.a n) u y / (D.scale (D.a n) y : ℂ))
  have hm (n : ℕ) : Measurable (f n) := by
    have hc : ContinuousOn (fun y => D.localGrad (D.a n) u y / (D.scale (D.a n) y : ℂ)) (e n) :=
      fun y h => ((cont_local h.2 (hu _ h.1)).div (cont_scale h.2).ofReal
        (Complex.ofReal_ne_zero.mpr (scale_pos h.2).ne')).continuousWithinAt
    exact measurable_indicator (hS.inter (D.c _).open_source.measurableSet) hc
  have he : S.indicator (D.grad u) = fun y => f (D.pick y) y := by
    funext y
    unfold f
    by_cases h : y ∈ S
    · rw [indicator_of_mem h,indicator_of_mem (show y ∈ e (D.pick y) from ⟨h,D.chosen y⟩)]
      rfl
    · rw [indicator_of_notMem h,indicator_of_notMem (show y ∉ e (D.pick y) from fun h' => h h'.1)]
  rw [he]
  have ha := (measurable_from_prod_countable_right (f:=fun t : ℕ × X => f t.1 t.2) hm).comp
    (D.measurable_pick.prodMk measurable_id)
  exact ha

end Surface

end ANNS.ChapterIII.Uniformization
