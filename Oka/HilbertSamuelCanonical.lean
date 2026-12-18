module

public import Oka.HilbertSamuelLaw

/-! Uniqueness of the integral numerator, canonical polynomial and exact range of polynomiality. -/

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

theorem Generates.unique (h : Generates d p b) (t : Generates d q b) : p = q := by
  have e : expansion d p = expansion d q :=
    PowerSeries.ext fun n => (h n).trans (t n).symm
  have j : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  exact Polynomial.map_injective _ j (Polynomial.coe_injective ℚ
    ((PowerSeries.invOneSubPow ℚ (d+1)).mul_left_inj.mp e))

theorem HasSeries.unique (h : HasSeries d b) : ∃! p, Generates d p b := by
  obtain ⟨p,t⟩ := h
  exact ⟨p,t,fun _ u => u.unique t⟩

def poly (b : ℕ → ℕ) : Polynomial ℚ :=
  if l : ∃ P, Law b P then l.choose else 0

theorem Law.eq {P : Polynomial ℚ} (h : Law b P) : poly b = P := by
  have l : ∃ P, Law b P := ⟨_,h⟩
  rw [poly,dite_eq_left l]
  exact Law.unique l.choose_spec h

theorem HasSeries.poly_law (h : HasSeries d b) : Law b (poly b) := by
  obtain ⟨P,_,t⟩ := h.law
  rw [t.eq]
  exact t

theorem HasSeries.bound (h : HasSeries d b) : (poly b).natDegree ≤ d := by
  obtain ⟨P,v,t⟩ := h.law
  rwa [t.eq]

theorem Generates.exact (h : Generates d p b) (hn : p.natDegree < n) :
    (poly b).eval (n : ℚ) = (b n : ℚ) := by
  have l : (rational p).natDegree < n := lt_of_le_of_lt Polynomial.natDegree_map_le hn
  rw [h.law.eq,← Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval _ l]
  exact h n
end Oka.Grauert.HilbertSamuel
