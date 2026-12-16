module

public import ANNS.ChapterIII.HardyAnalyticBound
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # ANNS III.1.27. The Hilbert completion of the polynomials and continuous coefficient maps -/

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

def monomialTrace (r : ℝ) (a : ι → ℕ) : L2 ι :=
  traceL r ⟨fun z ↦ mono a (r • z.val),(mono_continuous a).comp (by fun_prop)⟩

/-- The completion of the polynomials, realized as their closed span in boundary L². -/
def hilbert (ι : Type) [Fintype ι] (r : ℝ) : Submodule ℂ (L2 ι) :=
  (Submodule.span ℂ (Set.range (monomialTrace (ι := ι) r))).topologicalClosure

theorem hilbert_closed : IsClosed (hilbert ι r : Set (L2 ι)) :=
  Submodule.isClosed_topologicalClosure _

instance hilbert_complete (ι : Type) [Fintype ι] (r : ℝ) : CompleteSpace (hilbert ι r) :=
  hilbert_closed.isComplete.completeSpace_coe

theorem monomialTrace_mem (r : ℝ) (a : ι → ℕ) : monomialTrace r a ∈ hilbert ι r :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self a))

theorem monomialTrace_sq (hr : 0 ≤ r) (a : ι → ℕ) :
    ‖monomialTrace r a‖ ^ 2 = energy r (mono a) := traceL_energy hr _ fun _ ↦ rfl

theorem monomialTrace_ne_zero [Nonempty ι] (hr : 0 < r) (a : ι → ℕ) : monomialTrace r a ≠ 0 := by
  have hp : 0 < ‖monomialTrace r a‖ ^ 2 := by
    rw [monomialTrace_sq hr.le,mono_energy (mem_indices.mpr rfl)]
    exact mul_pos (pow_pos hr _) (moment_pos a)
  exact fun e ↦ by simp [e] at hp

theorem orthogonal_traces (r : ℝ) {a b : ι → ℕ} (h : a ≠ b) :
    inner ℂ (monomialTrace r a) (monomialTrace r b) = 0 := by
  unfold monomialTrace traceL
  rw [smul_apply,smul_apply,inner_smul_left,inner_smul_right,
    MeasureTheory.ContinuousMap.inner_toLp]
  suffices (∫ z : S ι, mono b (r • z.val) * conj (mono a (r • z.val)) ∂area ι) = 0 by
    exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ this)
  simp_rw [mono_real_smul,map_mul]
  calc
    _ = ((r : ℂ) ^ (∑ i, b i) * conj ((r : ℂ) ^ (∑ i, a i))) *
        ∫ z : S ι, mono b z * conj (mono a z) ∂area ι := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      ring
    _ = 0 := by rw [mono_orthogonal h.symm,mul_zero]

def coefficient (r : ℝ) (a : ι → ℕ) : L2 ι →L[ℂ] ℂ :=
  (inner ℂ (monomialTrace r a) (monomialTrace r a))⁻¹ • innerSL ℂ (monomialTrace r a)

theorem coefficient_trace [Nonempty ι] (hr : 0 < r) (a b : ι → ℕ) :
    coefficient r a (monomialTrace r b) = if b = a then 1 else 0 := by
  rw [coefficient,smul_apply,smul_eq_mul,innerSL_apply_apply]
  split
  · subst b
    exact inv_mul_cancel₀ (mt inner_self_eq_zero.mp (monomialTrace_ne_zero hr _))
  · rw [orthogonal_traces _ (Ne.symm ‹b ≠ a›),mul_zero]

theorem hilbert_ext_zero [Nonempty ι] (hr : 0 < r) {x : L2 ι} (hx : x ∈ hilbert ι r)
    (h : ∀ a, coefficient r a x = 0) : x = 0 := by
  have h0 (a : ι → ℕ) : inner ℂ (monomialTrace r a) x = 0 := by
    have he := h a
    rw [coefficient,smul_apply,smul_eq_mul,innerSL_apply_apply] at he
    exact (mul_eq_zero.mp he).resolve_left
      (inv_ne_zero (mt inner_self_eq_zero.mp (monomialTrace_ne_zero hr _)))
  have hz : x ∈ (hilbert ι r)ᗮ := by
    rw [hilbert,Submodule.orthogonal_closure,Submodule.mem_orthogonal]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨a,rfl⟩ := hy; exact h0 a
    | zero => exact inner_zero_left _
    | add _ _ _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
    | smul c _ _ ha => rw [inner_smul_left,ha,mul_zero]
  exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hx hz)

end ANNS.ChapterIII.Hardy
