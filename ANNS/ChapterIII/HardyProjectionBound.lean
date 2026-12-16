module

public import ANNS.ChapterIII.HardyDiscRegular
public import ANNS.ChapterIII.HardyDiscNorm

/-! # ANNS III.1.24. Estimates for the projection and the divided tail -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open Oka.Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K U : Set E} {r ρ : ℝ} {f g : E × W Unit → ℂ}

open UniformSpace
variable [CompactSpace ↥K] {hr : 0 < r}

def M (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (K : Set E) [CompactSpace ↥K]
    (hr : 0 < r) (n : ℕ) : A K Unit hr →L[ℂ] A K Unit hr :=
  multiply hr (regular_power K r n)

theorem M_ofAnalytic (hr : 0 < r) (n : ℕ) (hf : RegularOn K r f) :
    M E K hr n (ofAnalytic hr hf) = ofAnalytic hr ((regular_power K r n).mul hf) := by
  refine ev_ext fun p hp ↦ ?_
  rw [M,ev_multiply _ _ hp,ev_ofAnalytic _ _ hp,ev_ofAnalytic _ _ hp]

theorem norm_M (n : ℕ) (a : A K Unit hr) : ‖M E K hr n a‖ = r^n * ‖a‖ := by
  refine Hardy.induction (p := fun b : A K Unit hr ↦ ‖M E K hr n b‖ = r^n * ‖b‖) a ?_
  intro g hg
  rw [M_ofAnalytic,← Submodule.norm_coe,← Submodule.norm_coe,ContinuousMap.norm_eq_iSup_norm,
    ContinuousMap.norm_eq_iSup_norm,Real.mul_iSup_of_nonneg (pow_nonneg hr.le _)]
  refine iSup_congr fun z ↦ ?_
  exact trace_mul_eq hr.le (pow_nonneg hr.le _) (slice_regular (regular_power K r n) z.property)
    (slice_regular hg z.property) (norm_power_sphere hr.le n)

theorem injective_M (n : ℕ) : Function.Injective (M E K hr n) := by
  refine (injective_iff_map_eq_zero _).mpr fun a h ↦ ?_
  have e := norm_M n a
  rw [h,norm_zero] at e
  exact norm_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero n hr.ne'))

variable [FiniteDimensional ℂ E]

theorem analytic_decomposition (hr : 0 < r) (n : ℕ) (hf : RegularOn K r f) :
    ofAnalytic hr hf = ofAnalytic hr (partialSum_regular hr.le hf n) +
      M E K hr n (ofAnalytic hr (tail_regular hr.le hf n)) := by
  rw [M_ofAnalytic,← ofAnalytic_add]
  exact ofAnalytic_ext hr _ _ fun p _ ↦ decomposition f n p

theorem projection_bounds (hr : 0 < r) (n : ℕ) (hf : RegularOn K r f) :
    ‖ofAnalytic hr (partialSum_regular hr.le hf n)‖ ≤ ‖ofAnalytic hr hf‖ ∧
    ‖ofAnalytic hr (tail_regular hr.le hf n)‖ ≤ (r^n)⁻¹ * ‖ofAnalytic hr hf‖ := by
  let a := ofAnalytic hr hf
  let b := ofAnalytic hr (partialSum_regular hr.le hf n)
  let c := ofAnalytic hr (tail_regular hr.le hf n)
  have h : M E K hr n c = a - b := eq_sub_of_add_eq' (analytic_decomposition hr n hf).symm
  have hd (z : K) : ‖b.val z‖ ≤ ‖a.val z‖ ∧ ‖a.val z - b.val z‖ ≤ ‖a.val z‖ := by
    have hh := slice_regular hf z.property
    have hp := slice_regular (partialSum_regular hr.le hf n) z.property
    obtain ⟨P,hP⟩ := hh _ (mem_closedBall_self hr.le)
    have hi := formula_117 hr.le hh hP (Finset.range n)
    rw [← partialSum_truncation n z.val hP] at hi
    have hs : a.val z - b.val z = trace hr.le (hh.sub hp) :=
      (map_sub (traceL r) (boundary hr.le hh) (boundary hr.le hp)).symm
    rw [hs,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← sq_le_sq₀ (norm_nonneg (trace _ _)) (norm_nonneg _)]
    rw [← trace_sq hr.le hh,← trace_sq hr.le hp,← trace_sq hr.le (hh.sub hp)] at hi
    exact hi
  constructor
  · exact (b.val.norm_le (norm_nonneg a)).mpr fun z ↦
      (hd z).1.trans (a.val.norm_coe_le_norm z)
  · change ‖c‖ ≤ (r^n)⁻¹ * ‖a‖
    rw [le_inv_mul_iff₀ (pow_pos hr _),← norm_M,h]
    exact ((a-b).val.norm_le (norm_nonneg a)).mpr fun z ↦
      (hd z).2.trans (a.val.norm_coe_le_norm z)

end ANNS.ChapterIII.Hardy
