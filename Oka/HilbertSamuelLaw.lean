module

public import Oka.HilbertSamuelInclusion

/-! Rationality and a polynomial law for the counting function of every lower diagram. -/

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

theorem Down.series (h : Down D) : HasSeries d (count D) := by
  obtain ⟨F,l,e⟩ := generated h
  obtain ⟨G,t,k⟩ := generate_all d r
  have u := (cones_series t).1
  have v := (cones_series l).1
  rw [k] at u
  rw [e] at v
  apply u.remove v
  intro n
  have j : Disjoint (terms D n) (terms Dᶜ n) :=
    Set.disjoint_left.mpr fun _ s w => w.1 s.1
  simp only [count]
  rw [← Set.ncard_union_eq j (terms_finite _ _) (terms_finite _ _)]
  simp only [terms,← union_inter_distrib_right,union_compl_self]

theorem Realized.series (h : Realized d r b) : HasSeries d b := by
  obtain ⟨D,l,rfl⟩ := h
  exact l.series

def Law (b : ℕ → ℕ) (P : Polynomial ℚ) : Prop :=
  ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) = (b n : ℚ)

theorem Generates.law (h : Generates d p b) :
    Law b ((rational p).hilbertPoly (d+1)) := by
  filter_upwards [eventually_gt_atTop (rational p).natDegree] with n hn
  rw [← Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval _ hn]
  exact h n

theorem Law.unique {P Q : Polynomial ℚ} (a : Law b P) (l : Law b Q) : P = Q := by
  obtain ⟨k,e⟩ := eventually_atTop.1 (Eventually.and a l)
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Set.Ici_infinite k).image Nat.cast_injective.injOn).mono
  rintro _ ⟨n,hn,rfl⟩
  exact (e n hn).1.trans (e n hn).2.symm

theorem HasSeries.law (h : HasSeries d b) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧ Law b P := by
  obtain ⟨p,t⟩ := h
  refine ⟨_,?_,t.law⟩
  by_cases v : (rational p).hilbertPoly (d+1) = 0
  · rw [v,Polynomial.natDegree_zero]
    exact Nat.zero_le d
  rw [Polynomial.natDegree_hilbertPoly_of_ne_zero v]
  omega
end Oka.Grauert.HilbertSamuel
