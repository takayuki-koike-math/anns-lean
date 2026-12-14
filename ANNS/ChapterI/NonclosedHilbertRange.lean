module

public import ANNS.ChapterI.ClosedRange
public import ANNS.ChapterI.UnboundedAdjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # I.8.64: an injective self-adjoint operator with nonclosed range

The actual bounded operator on complex l² sends (u_n) to (u_n/(n+1)).
Unit coordinate vectors rule out any inverse bound. The Banach closed-range
criterion therefore proves that its range is not closed. This gives a concrete
Hilbert-space obstruction; it is not claimed to be a differential operator.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped InnerProductSpace

namespace ANNS.NonclosedRange

abbrev H := lp (fun _ : ℕ ↦ ℂ) 2

def coefficient (n : ℕ) : ℝ := 1/((n : ℝ)+1)

theorem coefficient_pos (n : ℕ) : 0 < coefficient n := by unfold coefficient; positivity

theorem coefficient_le_one (n : ℕ) : coefficient n ≤ 1 := by
  unfold coefficient
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem coefficient_norm (n : ℕ) : ‖(coefficient n : ℂ)‖=coefficient n := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (coefficient_pos n)]

theorem coefficient_mul_bound (n : ℕ) (z : ℂ) : ‖(coefficient n : ℂ)*z‖ ≤ ‖z‖ := by
  rw [norm_mul,coefficient_norm]
  exact mul_le_of_le_one_left (norm_nonneg z) (coefficient_le_one n)

def diagonalLM : H →ₗ[ℂ] H where
  toFun u := ⟨fun n ↦ (coefficient n : ℂ)*u n,
    (lp.memℓp u).mono' (fun n ↦ coefficient_mul_bound n (u n))⟩
  map_add' u v := by ext n; exact mul_add _ _ _
  map_smul' c u := by ext n; exact mul_left_comm _ _ _

def diagonal : H →L[ℂ] H := diagonalLM.mkContinuous 1 (fun u ↦ by
  rw [one_mul]
  exact lp.norm_mono (by norm_num) (fun n ↦ coefficient_mul_bound n (u n)))

theorem diagonal_apply (u : H) (n : ℕ) : diagonal u n=(coefficient n : ℂ)*u n := rfl

theorem diagonal_injective : Injective diagonal := by
  intro u v h
  ext n
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (coefficient_pos n)))
    (congrArg (fun w : H ↦ w n) h)

theorem diagonal_single (n : ℕ) (z : ℂ) :
    diagonal (lp.single 2 n z)=lp.single 2 n ((coefficient n : ℂ)*z) := by
  ext k
  by_cases h : k=n
  · subst k; simp [diagonal_apply]
  · simp [diagonal_apply,h]

theorem diagonal_isSelfAdjoint : IsSelfAdjoint diagonal := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  change inner ℂ ((coefficient n : ℂ) • u n) (v n)=
    inner ℂ (u n) ((coefficient n : ℂ) • v n)
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem range_not_closed : ¬ IsClosed (Set.range diagonal) := by
  intro hc
  obtain ⟨K,hK⟩ := diagonal.antilipschitz_of_injective_of_isClosed_range diagonal_injective hc
  have hbound (n : ℕ) : 1 ≤ (K : ℝ)*coefficient n := by
    have h := hK.le_mul_dist (lp.single 2 n (1 : ℂ)) 0
    simpa only [map_zero,dist_zero_right,diagonal_single,lp.norm_single (by norm_num : (0 : ENNReal) < 2),
      norm_one,mul_one,coefficient_norm] using h
  have ht : Tendsto (fun n ↦ (K : ℝ)*coefficient n) atTop (𝓝 0) := by
    simpa only [coefficient,mul_zero] using
      (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (K : ℝ)*(1/((n : ℝ)+1))) atTop (𝓝 ((K : ℝ)*0)))
  have : (1 : ℝ) ≤ 0 := ge_of_tendsto ht (Eventually.of_forall hbound)
  norm_num at this

theorem pmap_isClosed : (diagonal.toPMap ⊤).IsClosed := by
  have he : ((diagonal.toPMap ⊤).graph : Set (H × H))=
      {w | diagonal w.1=w.2} := by
    ext w
    change w ∈ (diagonal.toPMap ⊤).graph ↔ diagonal w.1=w.2
    constructor
    · intro h
      obtain ⟨u,hu,he⟩ := ((diagonal.toPMap ⊤).mem_graph_iff).mp h
      change diagonal u.val=w.2 at he
      rwa [hu] at he
    · intro h
      exact ((diagonal.toPMap ⊤).mem_graph_iff).mpr ⟨⟨w.1,Submodule.mem_top⟩,rfl,h⟩
  change IsClosed ((diagonal.toPMap ⊤).graph : Set (H × H))
  rw [he]
  exact isClosed_eq (diagonal.continuous.comp continuous_fst) continuous_snd

theorem pmap_adjoint : (diagonal.toPMap ⊤).adjoint=diagonal.toPMap ⊤ := by
  rw [diagonal.toPMap_adjoint_eq_adjoint_toPMap_of_dense (by simp),
    ContinuousLinearMap.isSelfAdjoint_iff'.mp diagonal_isSelfAdjoint]

theorem pmap_range : Set.range (diagonal.toPMap ⊤).toFun=Set.range diagonal := by
  ext y
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u.val,rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨⟨u,Submodule.mem_top⟩,rfl⟩

theorem pmap_range_not_closed : ¬ IsClosed (Set.range (diagonal.toPMap ⊤).toFun) := by
  rw [pmap_range]
  exact range_not_closed

end ANNS.NonclosedRange
