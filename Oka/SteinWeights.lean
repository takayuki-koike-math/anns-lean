module

public import Oka.SteinFrames

/-! Transition matrices and geometric weights allowing for the norm loss at each change of ambient space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {M : SheafOfModules.{0} A.R} {E : Tower A}

namespace Frame
variable (F : Frame E M)


def down (n : ℕ) (m : F.matrix n) (a : F.Row (n+1)) : F.Row n :=
  fun i => ∑ j, ρ A.R (E.inc n) (a j) * m j i

theorem combine_down (n : ℕ) {m : F.matrix n} (h : F.Links n m) (a : F.Row (n+1)) :
    F.combine n (F.down n m a) = E.down (forgetMod M) (F.combine (n+1) a) := by
  change (∑ i, F.down n m a i • F.gen n i) =
    rst M (E.inc n) (∑ j, a j • F.gen (n+1) j)
  simp only [down,Finset.sum_smul,mul_smul,rst_sum,rst_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.smul_sum]
  exact congrArg (ρ A.R (E.inc n) (a j) • ·) (h j)

theorem eval_down (n : ℕ) (m : F.matrix n) (a : F.Row (n+1)) (i : F.J n) (x : E.L n) :
    A.ev x (F.down n m a i) =
      ∑ j, A.ev ⟨x.val,E.inc n x.property⟩ (a j) * A.ev x (m j i) := by
  simp only [down,map_sum,map_mul,A.res]

def terms (m : ∀ n, F.matrix n) (b : ∀ n, F.Row n) : ℕ → ∀ n, F.Row n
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

variable {F} {H ε : ℕ → ℝ} {m : ∀ n, F.matrix n} {b : ∀ n, F.Row n}


def Control (E : Tower A) (C : ℕ → ℝ) :=
  ∀ n (a : Coeff A.R (E.L (n+1))) (r : ℝ), 0 ≤ r → (E.P (n+1)).Lift a r →
    (E.P n).Lift (ρ A.R (E.inc n) a) (C n*r)

variable {C : ℕ → ℝ} {S : Set X}

theorem term_zero (hz : ∀ n, F.ZeroOn S n (b n)) (k n : ℕ) :
    F.ZeroOn S n (F.terms m b k n) := by
  induction k generalizing n with
  | zero => exact hz n
  | succ k ih =>
    intro i x hx
    rw [terms,eval_down]
    apply Finset.sum_eq_zero
    intro j _
    rw [ih _ j _ hx,zero_mul]

theorem term_bound (hm : ∀ n, F.bounded n (m n) (H n))
    (hc : ∀ n, 0 < C n) (hl : Control E C)
    (he : ∀ n, 0 < ε n) (h : F.Rate (fun n => C n * H n) ε)
    (hb : ∀ n i, (E.P n).Lift (b n i) (ε n)) (k n : ℕ) (i : F.J n) :
    (E.P n).Lift (F.terms m b k n i) (ε n * (1/2:ℝ)^k) := by
  induction k generalizing n with
  | zero => simpa only [pow_zero,mul_one,terms] using hb n i
  | succ k ih =>
    have he' := he (n+1)
    have hc' := hc n
    rw [terms]
    unfold down
    apply Piece.Lift.mono (Piece.lift_sum _ (fun j =>
      (hl n _ _ (by positivity) (ih _ j)).mul (hm n j i) (by positivity)))
    calc
      _ = Fintype.card (F.J (n+1)) * (ε (n+1) * (C n * H n)) * (1/2:ℝ)^k := by ring
      _ ≤ ε n / 2 * (1/2:ℝ)^k := mul_le_mul_of_nonneg_right (h n) (by positivity)
      _ = _ := by rw [pow_succ]; ring

end Frame

end Oka.Stein
