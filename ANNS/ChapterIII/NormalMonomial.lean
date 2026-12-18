module

public import ANNS.ChapterIII.NormalMultiplicity

/-! # ANNS III.2.62. Monomials, their hypersurface exponents, and the distinct point order -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.VanishingOrder

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Cut Filter Set
open scoped Topology Classical ENat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} [Fintype ι] {n m k : ℕ} {a b : HolGerm E}

open Hardy
open scoped Weierstrass

variable {P Q : FormalMultilinearSeries ℂ (W ι) ℂ} {f g : W ι → ℂ} {j : ι}

def monomial (α : ι → ℕ) : HolGerm (W ι) := ∏ i, axis i ^ α i

omit [Fintype ι] in
theorem germ_product (s : Finset ι) (u : ι → HolGerm E) [FiniteDimensional ℂ E] :
    pointOrder (∏ i ∈ s, u i) = ∑ i ∈ s, pointOrder (u i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,germ_one]
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,germ_mul,ih]

theorem monomial_order (α : ι → ℕ) :
    pointOrder (monomial α) = ((∑ i, α i : ℕ) : ℕ∞) := by
  simp only [monomial,germ_product,germ_pow,axis_order,nsmul_one,Nat.cast_sum]

theorem emult_axis (i j : ι) : emultiplicity (axis i) (axis j) = if i = j then 1 else 0 := by
  split
  · rename_i he
    subst i
    have hd : emultiplicity (axis j) (axis j) = ↑(1 : ℕ) := by
      refine emultiplicity_eq_of_dvd_of_not_dvd (by rw [pow_one]) ?_
      rw [pow_succ,pow_one]
      intro h
      exact axis_nonunit j (isUnit_of_dvd_one ((mul_dvd_mul_iff_left (axis_ne j)).mp
        (show axis j * axis j ∣ axis j * 1 by rw [mul_one];exact h)))
    simpa using hd
  rename_i he
  exact emultiplicity_eq_zero.mpr (distinct he)

omit [Fintype ι] in
theorem emult_product {S : Type} [CommRing S] [IsDomain S] {p : S}
    (hp : Prime p) (s : Finset ι) (v : ι → S) :
    emultiplicity p (∏ i ∈ s, v i) = ∑ i ∈ s, emultiplicity p (v i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.sum_empty,emultiplicity_eq_zero]
    exact fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h)
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,emultiplicity_mul hp,ih]

theorem monomial_exponent (j : ι) (α : ι → ℕ) :
    emultiplicity (axis j) (monomial α) = α j := by
  simp only [monomial,emult_product (axis_prime j),emultiplicity_pow (axis_prime j),emult_axis]
  simp

theorem example_2_62 :
    let z := axis (0 : Fin 2)
    let w := axis (1 : Fin 2)
    pointOrder (z^2 * w^3) = 5 ∧
    emultiplicity z (z^2 * w^3) = 2 ∧ emultiplicity w (z^2 * w^3) = 3 := by
  dsimp only
  rw [germ_mul,germ_pow,germ_pow,axis_order,axis_order,emultiplicity_mul (axis_prime _),
    emultiplicity_mul (axis_prime _)]
  simp only [emultiplicity_pow (axis_prime _),emult_axis]
  norm_num

end ANNS.ChapterIII.VanishingOrder
