module

public import Oka.Frames

/-! Weights for transition maps between successive finite systems of generators. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan.Sec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open AnalyticSheaf Transfer
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W T Y : Opens D}
variable {I J L : Type}
variable {M : Mod D}

variable {E : Exhaustion R D}
namespace Frames

variable (F : Frames E M)

abbrev CoeffAt (n : ℕ) := Row (F.J n) (E.L n)

def down (n : ℕ) (m : F.matrix n) (a : F.CoeffAt (n+1)) : F.CoeffAt n :=
  ∑ j, res (E.inc n) (a j) • m j

omit [FiniteDimensional ℂ V]
theorem combine_down (n : ℕ) {m : F.matrix n} (h : F.Links n m) (a : F.CoeffAt (n+1)) :
    combine (F.gen n) (F.down n m a) = rest M (E.inc n) (combine (F.gen (n+1)) a) := by
  rw [down,combine_comp,rest_combine]
  have e : (fun j => combine (F.gen n) (m j)) = cutRows (E.inc n) (F.gen (n+1)) :=
    funext h
  rw [e]

theorem eval_down (n : ℕ) (m : F.matrix n) (a : F.CoeffAt (n+1))
    (i : F.J n) (x : E.L n) :
    eval x (F.down n m a i) =
      ∑ j, eval ⟨x.val,E.inc n x.property⟩ (a j) * eval x (m j i) := by
  simp only [down,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,eval_res]

def terms (m : ∀ n, F.matrix n) (b : ∀ n, F.CoeffAt n) : ℕ → ∀ n, F.CoeffAt n
  | 0 => b
  | k+1 => fun n => F.down n (m n) (terms m b k (n+1))

def Rate (H ε : ℕ → ℝ) :=
  ∀ n, Fintype.card (F.J (n+1)) * (ε (n+1) * H n) ≤ ε n / 2

theorem weights {H : ℕ → ℝ} (hh : ∀ n, 0 < H n) :
    ∃ ε, (∀ n, 0 < ε n) ∧ F.Rate H ε := by
  let t (n : ℕ) := Fintype.card (F.J (n+1)) * H n
  let ε : ℕ → ℝ := Nat.rec 1 (fun n a => a / 2 / (t n + 1))
  have ht (n) : 0 ≤ t n := mul_nonneg (by positivity) (hh n).le
  have he (n) : 0 < ε n := by
    induction n with
    | zero => exact one_pos
    | succ n ih =>
      change 0 < ε n / 2 / (t n + 1)
      have := ht n
      positivity
  refine ⟨ε,he,fun n => ?_⟩
  have hv : ε (n+1) * (t n + 1) = ε n / 2 :=
    div_mul_cancel₀ _ (ne_of_gt (by have := ht n; positivity))
  calc
    _ = ε (n+1) * t n := by unfold t; ring
    _ ≤ ε (n+1) * (t n + 1) := mul_le_mul_of_nonneg_left (lt_add_one _).le (he (n+1)).le
    _ = _ := hv

variable {F} {H ε : ℕ → ℝ} {m : ∀ n, F.matrix n} {b : ∀ n, F.CoeffAt n}

theorem term_bound (hm : ∀ n, F.bounded n (m n) (H n))
    (he : ∀ n, 0 < ε n) (h : F.Rate H ε)
    (hb : ∀ n i (x : E.L n), ‖eval x (b n i)‖ ≤ ε n) (k n : ℕ)
    (i : F.J n) (x : E.L n) :
    ‖eval x (F.terms m b k n i)‖ ≤ ε n * (1/2:ℝ)^k := by
  induction k generalizing n with
  | zero => simpa only [pow_zero,mul_one,terms] using hb n i x
  | succ k ih =>
    rw [terms,eval_down]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j : F.J (n+1), ε (n+1) * (1/2:ℝ)^k * H n := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        have := he (n+1)
        exact mul_le_mul (ih _ j _) (hm n j i x) (norm_nonneg _) (by positivity)
      _ = Fintype.card (F.J (n+1)) * (ε (n+1) * H n) * (1/2:ℝ)^k := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        ring
      _ ≤ ε n / 2 * (1/2:ℝ)^k := mul_le_mul_of_nonneg_right (h n) (by positivity)
      _ = _ := by rw [pow_succ]; ring

end Frames

end Oka.Cartan.Sec
