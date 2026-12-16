module

public import ANNS.ChapterIII.Preparation
public import Mathlib.Algebra.Polynomial.OfFn

/-! # ANNS III.1.28. Division by a regular germ with a unique finite tuple of coefficients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Weierstrass
open Filter Polynomial
open scoped Topology Classical
open Oka (HolGerm germAt)
open Oka.HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {N : ℕ} {P Q : Polynomial (HolGerm V)} {f g : HolGerm (V × ℂ)}

/-- Coefficient vectors of length zero are allowed. The degree bound uses -∞ for 0. -/
theorem ofFn_coeff (h : P.degree < (N : WithBot ℕ)) :
    ofFn N (fun j : Fin N ↦ P.coeff j) = P := by
  ext i
  rcases lt_or_ge i N with hi | hi
  · rw [ofFn_coeff_eq_val_of_lt _ hi]
  · rw [ofFn_coeff_eq_zero_of_ge _ hi,coeff_eq_zero_of_degree_lt
      (h.trans_le (WithBot.coe_le_coe.mpr hi))]

theorem ofFn_eq_sum {R : Type} [CommRing R] [DecidableEq R] (a : Fin N → R) :
    ofFn N a = ∑ j : Fin N, C (a j) * X ^ (j : ℕ) := by
  simp only [ofFn_eq_sum_monomial,C_mul_X_pow_eq_monomial]

variable [FiniteDimensional ℂ V]

theorem Regular.ne_zero (h : Regular f N) : f ≠ 0 := by
  obtain ⟨⟨u,p⟩,⟨hu,hp,e⟩,_⟩ := theorem_1_29 h
  exact e.symm ▸ mul_ne_zero hu.ne_zero hp.ne_zero

theorem Regular.remainder_zero (h : Regular f N) (hr : P.degree < (N : WithBot ℕ))
    (hd : f ∣ polynomial P) : P = 0 := by
  obtain ⟨⟨u,p⟩,⟨_,hp,e⟩,_⟩ := theorem_1_29 h
  apply distinguished_remainder_zero p P N _ hp.2.2 hr
  · exact dvd_trans (show polynomial p ∣ f by rw [e];exact dvd_mul_left _ _) hd
  · rw [hp.degree]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)

theorem division_unique (h : Regular f N)
    (hp : P.degree < (N : WithBot ℕ)) (hq : Q.degree < (N : WithBot ℕ))
    {u v : HolGerm (V × ℂ)} (e : f * u + polynomial P = f * v + polynomial Q) :
    u = v ∧ P = Q := by
  have hd : f ∣ polynomial (P - Q) := by
    rw [map_sub]
    refine ⟨v-u,?_⟩
    rw [mul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (polynomial P), e])
  have eq := sub_eq_zero.mp (h.remainder_zero (degree_sub_le _ _ |>.trans_lt (max_lt hp hq)) hd)
  subst Q
  exact ⟨mul_left_cancel₀ h.ne_zero (add_right_cancel e),rfl⟩

theorem division (h : Regular f N) (g : HolGerm (V × ℂ)) :
    ∃! d : HolGerm (V × ℂ) × Polynomial (HolGerm V),
      d.2.degree < (N : WithBot ℕ) ∧ g = f * d.1 + polynomial d.2 := by
  obtain ⟨⟨u,p⟩,⟨hu,hp,e⟩,_⟩ := theorem_1_29 h
  obtain ⟨r,hr,q,hq⟩ := distinguished_division p hp.monic hp.center g
  obtain ⟨x,hx⟩ := (hu.dvd : u ∣ q)
  dsimp only at hp e
  rw [hp.natDegree] at hr
  have eq : g = f * x + polynomial r := by
    rw [hq,hx,e]
    change polynomial r + polynomial p * (u * x) = u * polynomial p * x + polynomial r
    ac_rfl
  refine ⟨(x,r),⟨hr,eq⟩,?_⟩
  rintro ⟨y,s⟩ ⟨hs,he⟩
  exact Prod.ext_iff.mpr (division_unique h hs hr (he.symm.trans eq))

/-- The quotient and the N coefficients in (131), including the empty tuple. -/
theorem theorem_1_28 (h : Regular f N) (g : HolGerm (V × ℂ)) :
    ∃! d : HolGerm (V × ℂ) × (Fin N → HolGerm V),
      g = f * d.1 + polynomial (∑ j : Fin N, C (d.2 j) * X ^ (j : ℕ)) := by
  simp_rw [← ofFn_eq_sum]
  obtain ⟨⟨q,r⟩,⟨hr,he⟩,_⟩ := division h g
  dsimp only at hr he
  refine ⟨(q,fun j ↦ r.coeff j),?_,?_⟩
  · dsimp only
    rw [ofFn_coeff hr]
    exact he
  · rintro ⟨u,a⟩ hu
    obtain ⟨h1,h2⟩ := division_unique h (ofFn_degree_lt a) hr (hu.symm.trans he)
    exact Prod.ext h1 (injective_ofFn N (h2.trans (ofFn_coeff hr).symm))

end ANNS.ChapterIII.Weierstrass
