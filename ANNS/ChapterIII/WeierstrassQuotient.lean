module

public import ANNS.ChapterIII.WeierstrassDivision
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # ANNS III.1.31. Polynomial and analytic quotients as algebras, formula (133) -/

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

/-- Scalar extension along the projection forgetting the last coordinate. -/
scoped instance firstAlgebra : Algebra (HolGerm V) (HolGerm (V × ℂ)) :=
  (polynomial.comp C).toAlgebra

/-- The inclusion A[w] → B. -/
def polynomialAlg : Polynomial (HolGerm V) →ₐ[HolGerm V] HolGerm (V × ℂ) where
  toRingHom := polynomial
  commutes' _ := rfl

theorem polynomialAlg_injective :
    Function.Injective (polynomialAlg (V := V)) :=
  (injective_iff_map_eq_zero _).mpr fun p ↦ (polynomial_eq_zero_iff p).mp

abbrev PolyQuot (P : Polynomial (HolGerm V)) := Polynomial (HolGerm V) ⧸ Ideal.span {P}

abbrev GermQuot (P : Polynomial (HolGerm V)) :=
  HolGerm (V × ℂ) ⧸ Ideal.span {polynomial P}

def classOf (P : Polynomial (HolGerm V)) : HolGerm (V × ℂ) →ₐ[HolGerm V] GermQuot P :=
  Ideal.Quotient.mkₐ _ _

theorem classOf_eq_zero : classOf P f = 0 ↔ polynomial P ∣ f :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem classOf_surjective (P : Polynomial (HolGerm V)) :
    Function.Surjective (classOf P) := Ideal.Quotient.mk_surjective

def quotientMap (P : Polynomial (HolGerm V)) : PolyQuot P →ₐ[HolGerm V] GermQuot P :=
  Ideal.Quotient.liftₐ _ ((classOf P).comp polynomialAlg) fun _ he ↦
    classOf_eq_zero.mpr (map_dvd polynomial (Ideal.mem_span_singleton.mp he))

theorem quotientMap_mk (P Q : Polynomial (HolGerm V)) :
    quotientMap P (Ideal.Quotient.mk _ Q) = classOf P (polynomial Q) := rfl

variable [FiniteDimensional ℂ V]

theorem quotientMap_injective (h : Distinguished P N) :
    Function.Injective (quotientMap P) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨Q,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientMap_mk,classOf_eq_zero,h.dvd_iff,Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  exact id

theorem remainder_exists (h : Distinguished P N) (x : GermQuot P) :
    ∃ Q : Polynomial (HolGerm V), Q.degree < (N : WithBot ℕ) ∧
      classOf P (polynomial Q) = x := by
  obtain ⟨g,rfl⟩ := classOf_surjective P x
  obtain ⟨r,hr,q,e⟩ := distinguished_division P h.monic h.center g
  rw [h.natDegree] at hr
  refine ⟨r,hr,?_⟩
  rw [e,map_add,map_mul,classOf_eq_zero.mpr (dvd_refl _),zero_mul,add_zero]

theorem quotientMap_surjective (h : Distinguished P N) :
    Function.Surjective (quotientMap P) := by
  intro x
  obtain ⟨Q,_,e⟩ := remainder_exists h x
  exact ⟨Ideal.Quotient.mk _ Q,e⟩

/-- The quotient isomorphism induced by the actual inclusion into analytic germs. -/
def proposition_1_31_algebra (h : Distinguished P N) : PolyQuot P ≃ₐ[HolGerm V] GermQuot P :=
  AlgEquiv.ofBijective (quotientMap P) ⟨quotientMap_injective h,quotientMap_surjective h⟩

theorem proposition_1_31_algebra_mk (h : Distinguished P N) (Q : Polynomial (HolGerm V)) :
    proposition_1_31_algebra h (Ideal.Quotient.mk _ Q) = classOf P (polynomial Q) := rfl

end ANNS.ChapterIII.Weierstrass
