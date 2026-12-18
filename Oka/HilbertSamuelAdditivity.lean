module

public import Oka.HilbertSamuelTranslation

/-! Upper and lower coefficient inequalities and strict degree drop when a nonzero term fits in the shift difference. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {d r n k : ℕ}
variable {b c : ℕ → ℕ} {P Q : Polynomial ℚ} {f : ℚ → ℚ} {t : ℚ}
variable {a : ℕ → ℕ} {A : Polynomial ℚ}

theorem Law.add (u : Law b P) (v : Law c Q) :
    Law (fun n => b n + c n) (P+Q) := by
  filter_upwards [u,v] with _ l e
  rw [Polynomial.eval_add,l,e,Nat.cast_add]

theorem upper_coefficient (l : Law a A) (u : Law b P) (v : Law c Q)
    (e : A.natDegree ≤ d) (p : P.natDegree ≤ d) (q : Q.natDegree ≤ d)
    (h : ∀ n, a n ≤ b n + c n) : A.coeff d ≤ P.coeff d + Q.coeff d := by
  rw [← Polynomial.coeff_add]
  exact compare_coeff e ((Polynomial.natDegree_add_le _ _).trans (max_le p q))
    (l.compare (u.add v) (Eventually.of_forall h))

theorem lower_coefficient (l : Law a A) (u : Law b P) (v : Law c Q)
    (e : A.natDegree ≤ d) (p : P.natDegree ≤ d) (q : Q.natDegree ≤ d)
    (h : ∀ n, b (k+n) + c n ≤ a (k+n)) : P.coeff d + Q.coeff d ≤ A.coeff d := by
  have j : (translate k P).natDegree ≤ d := by rwa [translate_degree]
  have t : (translate k A).natDegree ≤ d := by rwa [translate_degree]
  rw [← translate_coeff k p,← translate_coeff k e,← Polynomial.coeff_add]
  exact compare_coeff ((Polynomial.natDegree_add_le _ _).trans (max_le j q)) t
    (((u.translate k).add v).compare (l.translate k) (Eventually.of_forall h))

theorem strict_degree (u : Law b P) (v : Law c Q) (z : P ≠ 0)
    (h : ∀ n, b (k+n) + c n ≤ c (k+n)) : P.natDegree < Q.natDegree := by
  by_contra! l
  have e := lower_coefficient v u v l le_rfl l h
  rw [Polynomial.coeff_natDegree] at e
  have g : 0 < P.leadingCoeff :=
    lt_of_le_of_ne u.nonneg (Polynomial.leadingCoeff_ne_zero.mpr z).symm
  linarith
end Oka.Grauert.HilbertSamuel
