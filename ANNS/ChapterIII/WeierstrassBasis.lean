module

public import ANNS.ChapterIII.WeierstrassQuotient
public import Mathlib.LinearAlgebra.StdBasis

/-! # ANNS III.1.31. Polynomial representatives and the free basis, formula (134) -/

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

def coefficientsMap (P : Polynomial (HolGerm V)) (N : ℕ) :
    (Fin N → HolGerm V) →ₗ[HolGerm V] GermQuot P :=
  ((classOf P).comp polynomialAlg).toLinearMap.comp (ofFn N)

theorem coefficientsMap_apply (a : Fin N → HolGerm V) :
    coefficientsMap P N a = classOf P (polynomial (ofFn N a)) := rfl

variable [FiniteDimensional ℂ V]

theorem coefficientsMap_bijective (h : Distinguished P N) :
    Function.Bijective (coefficientsMap P N) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    rw [coefficientsMap_apply,classOf_eq_zero] at ha
    apply injective_ofFn N
    rw [map_zero]
    exact distinguished_remainder_zero P _ N
      (by rw [h.degree]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)) h.2.2
      (ofFn_degree_lt _) ha
  · intro x
    obtain ⟨Q,hQ,rfl⟩ := remainder_exists h x
    refine ⟨fun j : Fin N ↦ Q.coeff j,?_⟩
    rw [coefficientsMap_apply,ofFn_coeff hQ]

def proposition_1_31_module (h : Distinguished P N) :
    (Fin N → HolGerm V) ≃ₗ[HolGerm V] GermQuot P :=
  LinearEquiv.ofBijective _ (coefficientsMap_bijective h)

theorem proposition_1_31_module_apply (h : Distinguished P N) (a : Fin N → HolGerm V) :
    proposition_1_31_module h a =
      classOf P (polynomial (∑ i : Fin N, C (a i) * X ^ (i : ℕ))) := by
  rw [← ofFn_eq_sum]
  rfl

/-- The inverse of (134) extracts the coefficients of the unique remainder. -/
theorem proposition_1_31_module_symm (h : Distinguished P N)
    (hr : Q.degree < (N : WithBot ℕ)) (hg : polynomial P ∣ g - polynomial Q) :
    (proposition_1_31_module h).symm (classOf P g) = fun j : Fin N ↦ Q.coeff j := by
  apply (proposition_1_31_module h).injective
  rw [LinearEquiv.apply_symm_apply, proposition_1_31_module_apply,← ofFn_eq_sum,ofFn_coeff hr]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hg)

def powerBasis (h : Distinguished P N) : Module.Basis (Fin N) (HolGerm V) (GermQuot P) :=
  (Pi.basisFun _ _).map (proposition_1_31_module h)

theorem powerBasis_apply (h : Distinguished P N) (j : Fin N) :
    powerBasis h j = classOf P (polynomial X) ^ (j : ℕ) := by
  rw [powerBasis,Module.Basis.map_apply,Pi.basisFun_apply,proposition_1_31_module_apply,
    Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

theorem proposition_1_31_free (h : Distinguished P N) :
    Module.Free (HolGerm V) (GermQuot P) := Module.Free.of_basis (powerBasis h)

theorem proposition_1_31_finite (h : Distinguished P N) :
    Module.Finite (HolGerm V) (GermQuot P) := Module.Finite.of_basis (powerBasis h)

end ANNS.ChapterIII.Weierstrass
