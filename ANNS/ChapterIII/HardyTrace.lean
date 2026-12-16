module

public import ANNS.ChapterIII.HardyHilbert

/-! # ANNS III.1.27. Recovery of each Taylor coefficient from boundary data -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

variable {f : W ι → ℂ} {P : FormalMultilinearSeries ℂ (W ι) ℂ} {r ρ : ℝ}

theorem sphere_mem (hr : 0 ≤ r) (z : S ι) : r • z.val ∈ closedBall (0 : W ι) r := by
  simpa using radius_bound hr (a := 1) (by simp) z

def boundary (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) : C(S ι,ℂ) :=
  ⟨fun z ↦ f (r • z.val),hf.continuousOn.comp_continuous (by fun_prop) (sphere_mem hr)⟩

def trace (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) : L2 ι :=
  traceL r (boundary hr hf)

theorem trace_sq (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) :
    ‖trace hr hf‖ ^ 2 = energy r f := traceL_energy hr _ (fun _ ↦ rfl)

theorem trace_block (r : ℝ) (c : (ι → ℕ) → ℂ) (k : ℕ) {b : C(S ι,ℂ)}
    (hb : ∀ z, b z = block c k (r • z.val)) :
    traceL r b = ∑ a ∈ indices ι k, c a • monomialTrace r a := by
  let m (a : ι → ℕ) : C(S ι,ℂ) :=
    ⟨fun z ↦ mono a (r • z.val),(mono_continuous a).comp (by fun_prop)⟩
  have he : b = ∑ a ∈ indices ι k, c a • m a := by
    ext z
    rw [hb,ContinuousMap.sum_apply]
    rfl
  rw [he,map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ map_smul (traceL r) (c a) (m a)

theorem trace_expansion (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hP : HasFPowerSeriesAt f P 0) :
    HasSum (fun k ↦ ∑ a ∈ indices ι k, coefficients P a • monomialTrace r a) (trace hr hf) := by
  obtain ⟨F,b,hF,hb,h,_⟩ := series_boundary hr hf hP
  have e : F = boundary hr hf := ContinuousMap.ext hF
  have h' := (traceL r).hasSum h
  simp_rw [e,fun k ↦ trace_block r (coefficients P) k (hb k)] at h'
  exact h'

theorem trace_mem (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) :
    trace hr hf ∈ hilbert ι r := by
  obtain ⟨P,hP⟩ := hf 0 (mem_closedBall_self hr)
  apply hilbert_closed.mem_of_tendsto (trace_expansion hr hf hP).tendsto_sum_nat
  exact Eventually.of_forall fun n ↦ (hilbert ι r).sum_mem fun _ _ ↦
    (hilbert ι r).sum_mem fun a _ ↦ (hilbert ι r).smul_mem _ (monomialTrace_mem _ a)

theorem trace_coefficient [Nonempty ι] (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hP : HasFPowerSeriesAt f P 0) (a : ι → ℕ) :
    coefficient r a (trace hr.le hf) = coefficients P a := by
  apply ((coefficient r a).hasSum (trace_expansion hr.le hf hP)).unique
  have e (k : ℕ) :
      coefficient r a (∑ b ∈ indices ι k, coefficients P b • monomialTrace r b) =
      if (∑ i, a i) = k then coefficients P a else 0 := by
    simp only [map_sum,map_smul,coefficient_trace hr,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',mem_indices]
  simp_rw [e]
  exact hasSum_ite_eq' _ _

theorem trace_shrink [Nonempty ι] (hρ : 0 < ρ) (hr : ρ ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (a : ι → ℕ) :
    coefficient ρ a (trace hρ.le (hf.mono (closedBall_subset_closedBall hr))) =
    coefficient r a (trace (hρ.le.trans hr) hf) := by
  obtain ⟨P,hP⟩ := hf 0 (mem_closedBall_self (hρ.le.trans hr))
  rw [trace_coefficient hρ _ hP,trace_coefficient (hρ.trans_le hr) _ hP]

end ANNS.ChapterIII.Hardy
