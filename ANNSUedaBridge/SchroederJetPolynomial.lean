module

public import ANNSUedaBridge.SchroederFixedJet

/-! # ANNS IV.8.11. Polynomial representatives of all corrections -/

@[expose] public section
noncomputable section
open Set Function Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Dynamics.Schroeder
namespace ANNS.ChapterIV.Conjugacy

set_option maxHeartbeats 1050000
set_option Elab.async false

variable {n i : ℕ} {p q : Series} {l a b : ℂ} {u : Jet n}

open FormalMultilinearSeries

theorem lift_truncated (u : Jet n) (a : ℂ) (hi : n < i) :
    lift u a i = 0 :=
  coeff_eq_zero.mp (lift_gt u a hi)

theorem lift_converges (u : Jet n) (a : ℂ) : (lift u a).radius = ⊤ := by
  apply radius_eq_top_of_forall_image_add_eq_zero _ (n+1)
  exact fun m => lift_truncated _ _ (by omega)

theorem eval_coeff (p : Series) (i : ℕ) (w : ℂ) :
    p i (fun _ => w) = p.coeff i * w^i := by
  rw [apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]

/-- A concrete representative h of the given lower jet. -/
def polynomial (u : Jet n) (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, (lift u 0).coeff j * w^j

/-- A degree-n lift given by h(w)+b w^n. -/
def corrected (u : Jet n) (b w : ℂ) : ℂ := polynomial u w + b * w^n

theorem sum_eq_corrected (u : Jet n) (b : ℂ) : (lift u b).sum = corrected u b := by
  funext w
  unfold FormalMultilinearSeries.sum
  rw [tsum_eq_sum (s := Finset.range (n+1)), Finset.sum_range_succ, eval_coeff, lift_at]
  · change _ = polynomial u w + _
    refine congrArg (· + b * w^n) (Finset.sum_congr rfl ?_)
    intro j hj
    rw [eval_coeff, lift_lt _ _ (Finset.mem_range.mp hj), lift_lt _ _ (Finset.mem_range.mp hj)]
  · intro i hi
    have h : n < i := by
      rw [Finset.mem_range] at hi
      omega
    rw [lift_truncated u b h]
    rfl

theorem corrected_expansion (u : Jet n) (b : ℂ) :
    HasFPowerSeriesAt (corrected u b) (lift u b) 0 := by
  rw [← sum_eq_corrected]
  exact ((lift u b).hasFPowerSeriesOnBall (by rw [lift_converges]; exact ENNReal.zero_lt_top)).hasFPowerSeriesAt

theorem polynomial_expansion (u : Jet n) :
    HasFPowerSeriesAt (polynomial u) (lift u 0) 0 := by
  have e : corrected u 0 = polynomial u := by
    funext w
    rw [corrected, zero_mul, add_zero]
  exact e ▸ corrected_expansion u 0

theorem corrected_diff (u : Jet n) (a b w : ℂ) :
    corrected u b w - corrected u a w = (b-a)*w^n := by
  unfold corrected
  ring

theorem sum_below (p : Series) (n : ℕ) (w : ℂ) :
    p.partialSum n w = polynomial (jet n p) w := by
  unfold partialSum polynomial
  apply Finset.sum_congr rfl
  intro j hj
  rw [eval_coeff, lift_lt _ _ (Finset.mem_range.mp hj)]
  rfl

theorem sum_through (p : Series) (n : ℕ) (w : ℂ) :
    p.partialSum (n+1) w = corrected (jet n p) (p.coeff n) w := by
  rw [corrected, ← sum_below, partialSum, Finset.sum_range_succ, eval_coeff]
  rfl

end ANNS.ChapterIV.Conjugacy
