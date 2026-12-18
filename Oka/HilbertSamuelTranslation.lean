module

public import Oka.HilbertSamuelComparison

/-! Translation preserves degree and the leading coefficient, including degree zero. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {d r n k : ℕ}
variable {b c : ℕ → ℕ} {P Q : Polynomial ℚ} {f : ℚ → ℚ} {t : ℚ}

def translate (k : ℕ) (P : Polynomial ℚ) :=
  P.comp (Polynomial.X + Polynomial.C (k : ℚ))

theorem translate_degree (k : ℕ) (P : Polynomial ℚ) :
    (translate k P).natDegree = P.natDegree := by
  rw [translate,Polynomial.natDegree_comp,Polynomial.natDegree_X_add_C,mul_one]

theorem translate_leading (k : ℕ) (P : Polynomial ℚ) :
    (translate k P).leadingCoeff = P.leadingCoeff := by
  rw [translate,Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; decide),
    Polynomial.leadingCoeff_X_add_C,one_pow,mul_one]

theorem translate_coeff (k : ℕ) (u : P.natDegree ≤ d) :
    (translate k P).coeff d = P.coeff d := by
  rcases u.eq_or_lt with rfl|l
  · rw [Polynomial.coeff_natDegree,← translate_leading k,← Polynomial.coeff_natDegree,
      translate_degree]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt l,
    Polynomial.coeff_eq_zero_of_natDegree_lt (show (translate k P).natDegree < d by
      rwa [translate_degree])]

theorem Law.translate (h : Law b P) (k : ℕ) :
    Law (fun n => b (k+n)) (HilbertSamuel.translate k P) := by
  obtain ⟨N,t⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N] with n u
  rw [HilbertSamuel.translate,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_C,add_comm,← Nat.cast_add]
  exact t _ (u.trans (Nat.le_add_left _ _))

theorem Law.shift_le (u : Law b P) (v : Law c Q)
    (h : ∀ n : ℕ, b n ≤ c (k+n)) : P.natDegree ≤ Q.natDegree := by
  rw [← translate_degree k Q]
  exact u.degree_le (v.translate k) (Eventually.of_forall h)
end Oka.Grauert.HilbertSamuel
