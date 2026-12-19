module

public import ANNS.ChapterIII.SmoothLeviCurrent

/-! # ANNS III.2.113. Detecting the order of continuous densities by nonnegative tests -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open Plurisubharmonic.PotentialCurrent
open Function

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}


theorem density_integrable (hf : ContinuousOn f Ω) (ψ : RTest Ω) :
    Integrable (fun x ↦ f x * ψ x) MeasureTheory.volume := by
  simpa only [ContinuousLinearMap.mul_apply',mul_comm] using
    ψ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ)
      (hf.locallyIntegrableOn (μ := MeasureTheory.volume) Ω.isOpen.measurableSet)

theorem test_order (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω) :
    (∀ ψ : RTest Ω,(∀ x,0 ≤ ψ x) →
      (∫ x,f x * ψ x) ≤ ∫ x,g x * ψ x) ↔ ∀ x ∈ Ω,f x ≤ g x := by
  constructor
  · intro ht x hx
    by_contra! hneg
    have hmem := Ω.isOpen.mem_nhds hx
    have hs : (Ω : Set (H n)) ∩ {y | g y < f y} ∈ 𝓝 x :=
      inter_mem hmem ((hg.continuousAt hmem).eventually_lt (hf.continuousAt hmem) hneg)
    obtain ⟨a,ha,hca,hda,hra,hax⟩ := exists_contDiff_tsupport_subset (n := ⊤) hs
    let ψ : RTest Ω := ⟨a,hda,hca,ha.trans inter_subset_left⟩
    have hn (y : H n) : 0 ≤ ψ y := (hra (mem_range_self y)).1
    have hi := (density_integrable hf ψ).sub (density_integrable hg ψ)
    let u := fun y ↦ f y * ψ y - g y * ψ y
    have hc : Continuous u := continuous_iff_continuousAt.mpr (fun y ↦ by
      by_cases hy : y ∈ Ω
      · have hm := Ω.isOpen.mem_nhds hy
        exact ((hf.continuousAt hm).mul ψ.continuous.continuousAt).sub
          ((hg.continuousAt hm).mul ψ.continuous.continuousAt)
      · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
        have hl : y ∉ tsupport ψ := fun h ↦ hy (ψ.tsupport_subset h)
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hl] with z hz
        simp only [u,image_eq_zero_of_notMem_tsupport hz,mul_zero,sub_zero])
    have hp : 0 < ∫ y,u y := by
      apply integral_pos_of_integrable_nonneg_ne_zero (x := x) hc hi
      · intro y
        change 0 ≤ f y * ψ y - g y * ψ y
        by_cases hy : ψ y = 0
        · simp [hy]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (ha (subset_tsupport a hy)).2.le (hn y))
      · change f x * a x - g x * a x ≠ 0
        rw [hax,mul_one,mul_one]
        exact (sub_pos.mpr hneg).ne'
    unfold u at hp
    rw [integral_sub (density_integrable hf ψ) (density_integrable hg ψ)] at hp
    exact (ht ψ hn).not_gt (sub_pos.mp hp)
  intro ho ψ hn
  refine integral_mono (density_integrable hf ψ) (density_integrable hg ψ) (fun y ↦ ?_)
  by_cases hy : y ∈ Ω
  · exact mul_le_mul_of_nonneg_right (ho y hy) (hn y)
  simp [ψ.zero_on_compl hy]

end ANNS.ChapterIII.Plurisubharmonic.Representation
