module

public import Oka.ZeroEstimate

/-! Power sums control each entry, uniformly even at collisions of the values. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Weak
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
open Metric
variable {n : ℕ}

def moment (u : Fin n → ℂ) (j : Fin n) : ℂ := ∑ i, u i ^ (j.val+1)

/-- A test polynomial vanishing on every value except one proves the implication
even when some entries repeat, with their multiplicities accounted for. -/
theorem moment_zero {u : Fin n → ℂ} (h : ∀ j, moment u j = 0) : u = 0 := by
  have hz (P : ℂ[X]) (hp : P.natDegree < n) : (∑ i, P.eval (u i) * u i) = 0 := by
    rw [P.as_sum_range_C_mul_X_pow' hp, Finset.sum_range]
    simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.sum_mul,mul_assoc,← pow_succ]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, show (∑ i, u i ^ (j.val+1)) = 0
      from h j,mul_zero]
  funext a
  by_contra ha
  change u a ≠ 0 at ha
  let S := Finset.univ.filter fun i => u i ≠ u a
  let T := Finset.univ.filter fun i => u i = u a
  let P : ℂ[X] := ∏ i ∈ S, (X - C (u i))
  have hc : S.card < n := by
    simpa using Finset.card_lt_card (show S ⊂ Finset.univ from
      Finset.filter_ssubset.mpr ⟨a,Finset.mem_univ _,not_not.mpr rfl⟩)
  have hp : P.natDegree < n :=
    (natDegree_prod_le S _).trans_lt (by simpa using hc)
  have he (i) : P.eval (u i) * u i =
      if u i = u a then P.eval (u a) * u a else 0 := by
    by_cases e : u i = u a
    · simp [e]
    have hn : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
    rw [ite_eq_right e,show P.eval (u i) = 0 from
      (dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem (fun j => X-C (u j)) hn)),zero_mul]
  have hn : P.eval (u a) ≠ 0 := by
    unfold P
    rw [eval_prod,Finset.prod_ne_zero_iff]
    intro i hi
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (Finset.mem_filter.mp hi).2.symm
  have ht : T.card ≠ 0 := Finset.card_ne_zero.mpr ⟨a,by simp [T]⟩
  have hh := hz P hp
  rw [Finset.sum_congr rfl (fun i _ => he i),← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hh
  exact mul_ne_zero (Nat.cast_ne_zero.mpr ht) (mul_ne_zero hn ha) hh

theorem moment_uniform (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : Fin n → ℂ, ‖u‖ = 1 → ∃ j, ε ≤ ‖moment u j‖ := by
  let F (S : Set (Fin n → ℂ)) := ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ S, ∃ j, ε ≤ ‖moment u j‖
  suffices F (sphere 0 1) by simpa [F,mem_sphere] using this
  apply (isCompact_sphere (0 : Fin n → ℂ) 1).induction_on (p := F)
  · exact ⟨1,one_pos,by simp⟩
  · rintro S T hst ⟨ε,hε,h⟩
    exact ⟨ε,hε,fun u hu => h u (hst hu)⟩
  · rintro S T ⟨ε,hε,h⟩ ⟨δ,hδ,g⟩
    refine ⟨min ε δ,lt_min hε hδ,?_⟩
    rintro u (hu|hu)
    · obtain ⟨j,hj⟩ := h u hu
      exact ⟨j,(min_le_left ..).trans hj⟩
    · obtain ⟨j,hj⟩ := g u hu
      exact ⟨j,(min_le_right ..).trans hj⟩
  · intro u hu
    have hne : u ≠ 0 := by intro e; simp [e] at hu
    obtain ⟨j,hj⟩ := not_forall.mp (mt moment_zero hne)
    have hc : Continuous (fun u : Fin n → ℂ => ‖moment u j‖) := by unfold moment; fun_prop
    let ε := ‖moment u j‖ / 2
    exact ⟨{v | ε < ‖moment v j‖},mem_nhdsWithin_of_mem_nhds
      (hc.continuousAt.eventually_const_lt (half_lt_self (norm_pos_iff.mpr hj))),
      ε,half_pos (norm_pos_iff.mpr hj),fun v hv => ⟨j,le_of_lt hv⟩⟩

theorem moment_bound (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : Fin n → ℂ, (∀ j, ‖moment u j‖ < ε) →
      u = 0 ∨ ∃ j, ‖u‖ ^ n ≤ ‖moment u j‖ / ε := by
  obtain ⟨ε,hε,he⟩ := moment_uniform n
  refine ⟨ε,hε,fun u hu => or_iff_not_imp_left.mpr fun hne => ?_⟩
  have hpos := norm_pos_iff.mpr hne
  let a := (‖u‖ : ℂ)⁻¹
  have ha : ‖a‖ = ‖u‖⁻¹ := by simp [a]
  obtain ⟨j,hj⟩ := he (a • u) (by rw [norm_smul,ha,inv_mul_cancel₀ hpos.ne'])
  have hmul : moment (a • u) j = a ^ (j.val+1) * moment u j := by
    simp only [moment,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
  rw [hmul,norm_mul,norm_pow,ha,inv_pow,inv_mul_eq_div,le_div_iff₀ (pow_pos hpos _)] at hj
  have h1 : ‖u‖ ≤ 1 := by
    by_contra! h
    have hle : ε ≤ ε * ‖u‖ ^ (j.val+1) := le_mul_of_one_le_right hε.le
      (one_le_pow₀ h.le)
    exact (hu j).not_ge (hle.trans hj)
  refine ⟨j,(pow_le_pow_of_le_one hpos.le h1 j.isLt).trans ?_⟩
  rwa [le_div_iff₀ hε,mul_comm]

end Oka.Weak
