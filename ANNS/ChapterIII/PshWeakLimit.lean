module

public import ANNS.ChapterIII.LocalSmoothBounds

/-! # ANNS III.2.82. Passage to the weak limit on an arbitrary compact set of test support. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open MeasureTheory Metric Function ComplexTangent Bidegree TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology ENNReal ContDiff CompactlySupported ComplexOrder ComplexConjugate

open Positivity OneOne Levi Hypersurface Jet MeasureCoefficients TensorProduct Complex
open scoped TensorProduct

variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℝ} {x v : H n}

open Mollifier
open scoped Convolution
variable {s t r : ℝ} {g : H n → ℝ} {u : H n → WithBot ℝ} {V U : Set (H n)}

theorem weighted_convergence {K : Set (H n)}
    (hu : Psh K u) (hk : IsCompact K) (hr : 0 < r)
    (h : Room V r K) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ V)
    (he : ∀ᵐ x ∂MeasureTheory.volume,x ∈ V → u x = f x)
    (hi : Integrable (fun x ↦ f x * g x) MeasureTheory.volume) :
    Tendsto (fun j ↦ ∫ x, approxOn K r u j x * g x) atTop (𝓝 (∫ x, f x * g x)) := by
  obtain ⟨c,hc'⟩ := (upper_cut hu.upper 0).bddAbove_of_isCompact hk
  have hc'' (y) (hy : y ∈ K) : cut 0 u y ≤ c := hc' (mem_image_of_mem _ hy)
  have hi' : Integrable (fun x ↦ ‖f x * g x‖ + |c| * ‖g x‖) MeasureTheory.volume :=
    hi.norm.add ((hg.continuous.integrable_of_hasCompactSupport hc).norm.const_mul _)
  refine tendsto_integral_of_dominated_convergence _
    (fun j ↦ (product_finite (approxOn_smooth hu hk hr j) hg hc).aestronglyMeasurable) hi' ?_ ?_
  · intro j
    filter_upwards [he] with x hx
    by_cases hy : x ∈ tsupport g
    · have hl := approx_lower hu (h x (hs hy)) hr (hx (hs hy)) j
      have hh := approx_upper hu (h x (hs hy)) hr hc'' j
      simp only [norm_mul,← add_mul]
      exact mul_le_mul_of_nonneg_right (ANNS.OneVariable.abs_bound hl hh) (norm_nonneg _)
    simp [image_eq_zero_of_notMem_tsupport hy]
  · filter_upwards [he] with x hx
    by_cases hy : x ∈ tsupport g
    · exact (approx_converges hu (h x (hs hy)) hr (hx (hs hy))).mul_const (g x)
    simp [image_eq_zero_of_notMem_tsupport hy]

theorem weak_of_psh (hf : LocallyIntegrableOn f Ω MeasureTheory.volume) (hu : Psh Ω u)
    (he : u =ᵐ[MeasureTheory.volume.restrict (Ω : Set (H n))] Plane.ofReal f) : nonnegativeTrace Ω f := by
  intro v ψ hψ
  obtain ⟨V,K,r,ho,hs,hk,hkΩ,hr,h⟩ := room_compact ψ.hasCompactSupport Ω.isOpen ψ.tsupport_subset
  have hp := hu.mono hkΩ
  have hg := trace_smooth v ψ.contDiff
  have hts := trace_support v ψ.contDiff
  have hc : HasCompactSupport (traceDir v ψ) :=
    IsCompact.of_isClosed_subset ψ.hasCompactSupport (isClosed_tsupport _) hts
  apply ge_of_tendsto (weighted_convergence hp hk hr h hg hc (hts.trans hs) _ (trace_integrable hf v ψ))
  · exact Eventually.of_forall (fun j ↦ weak_smooth v (approxOn_smooth hp hk hr j)
      ho (approxOn_psh hp hk hr ho h j) ψ.contDiff ψ.hasCompactSupport hs hψ)
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp he] with x hx hx'
  exact hx (hkΩ (h.subset hr.le hx'))

theorem current_of_psh (hn : 1 ≤ n) (hf : LocallyIntegrableOn f Ω MeasureTheory.volume) (hu : Psh Ω u)
    (he : u =ᵐ[MeasureTheory.volume.restrict (Ω : Set (H n))] Plane.ofReal f) :
    semipositiveHessian Ω f hn :=
  (current_criterion hf hn).mpr (weak_of_psh hf hu he)

end ANNS.ChapterIII.Plurisubharmonic.Representation
