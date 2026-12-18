module

public import Oka.HilbertSamuelCone
public import Mathlib.RingTheory.Polynomial.HilbertPoly

/-! Exact generating functions with an integral polynomial numerator and denominator (1-X)^(d+1). -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {d r n k : ℕ}
variable {D E : Set (Term d r)} {t u : Term d r}
variable {b c a g : ℕ → ℕ} {p q : Polynomial ℤ}

def rational (p : Polynomial ℤ) := p.map (Int.castRingHom ℚ)

def expansion (d : ℕ) (p : Polynomial ℤ) : PowerSeries ℚ :=
  (rational p : PowerSeries ℚ) * ↑(PowerSeries.invOneSubPow ℚ (d+1))

def Generates (d : ℕ) (p : Polynomial ℤ) (b : ℕ → ℕ) : Prop :=
  ∀ n, PowerSeries.coeff n (expansion d p) = (b n : ℚ)

def HasSeries (d : ℕ) (b : ℕ → ℕ) : Prop :=
  ∃ p, Generates d p b

theorem expansion_add (d : ℕ) (p q : Polynomial ℤ) :
    expansion d (p + q) = expansion d p + expansion d q := by
  simp only [expansion,rational,Polynomial.map_add,Polynomial.coe_add,add_mul]

theorem expansion_sub (d : ℕ) (p q : Polynomial ℤ) :
    expansion d (p - q) = expansion d p - expansion d q := by
  simp only [expansion,rational,Polynomial.map_sub,Polynomial.coe_sub,sub_mul]

theorem zero_series (d : ℕ) : Generates d 0 (fun _ => 0) := by
  intro n
  simp [expansion,rational]

theorem HasSeries.remove (h : HasSeries d a) (t : HasSeries d b)
    (e : ∀ n, c n + b n = a n) : HasSeries d c := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,t⟩ := t
  refine ⟨p-q,fun n => ?_⟩
  rw [expansion_sub,map_sub,h,t,← e n,Nat.cast_add,add_sub_cancel_right]

theorem HasSeries.inclusion (h : HasSeries d a) (t : HasSeries d b) (k : HasSeries d c)
    (e : ∀ n, g n + c n = a n + b n) : HasSeries d g := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,t⟩ := t
  refine HasSeries.remove (a := fun n => a n + b n) ⟨p+q,fun n => ?_⟩ k e
  rw [expansion_add,map_add,h,t,Nat.cast_add]

theorem expansion_monomial (d k n : ℕ) :
    PowerSeries.coeff n (expansion d (Polynomial.X ^ k)) =
      if k ≤ n then ((n - k + d).choose d : ℚ) else 0 := by
  rw [expansion,rational,Polynomial.map_pow,Polynomial.map_X,Polynomial.coe_pow,
    Polynomial.coe_X,PowerSeries.coeff_X_pow_mul',
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ (Nat.succ_pos d),
    PowerSeries.coeff_mk,Nat.succ_sub_one,add_comm d]
end Oka.Grauert.HilbertSamuel
