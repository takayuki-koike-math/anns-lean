module

public import ANNS.ChapterIII.DoublePointStalk
public import Mathlib.Algebra.Polynomial.Div

/-! # ANNS III.2.31(ii). Comparing mathlib's dual numbers with the polynomial quotient in the text -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace DoublePoint

variable {D E : Opens ℂ}

open Oka TrivSqZeroExt
open scoped DualNumber

open Polynomial

def linearPart : Polynomial ℂ →+* DualNumber ℂ where
  toFun p := ⟨p.coeff 0,p.coeff 1⟩
  map_zero' := TrivSqZeroExt.ext (coeff_zero _) (coeff_zero _)
  map_one' := TrivSqZeroExt.ext (by change (1 : Polynomial ℂ).coeff 0 = 1; simp)
    (by change (1 : Polynomial ℂ).coeff 1 = 0; simp [coeff_one])
  map_add' p q := TrivSqZeroExt.ext (coeff_add _ _ _) (coeff_add _ _ _)
  map_mul' p q := TrivSqZeroExt.ext (mul_coeff_zero p q) (mul_coeff_one p q)

theorem linearPart_surjective : Function.Surjective linearPart := by
  rintro ⟨a,b⟩
  refine ⟨Polynomial.C a + Polynomial.C b * Polynomial.X,TrivSqZeroExt.ext ?_ ?_⟩
  · change (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff 0 = a
    simp
  · change (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff 1 = b
    simp

abbrev squareIdeal : Ideal (Polynomial ℂ) := Ideal.span {Polynomial.X ^ 2}

theorem linearPart_ker : RingHom.ker linearPart = squareIdeal := by
  refine Ideal.ext fun p ↦ ?_
  rw [RingHom.mem_ker,squareIdeal,Ideal.mem_span_singleton,X_pow_dvd_iff]
  constructor
  · intro h d hd
    rcases show d = 0 ∨ d = 1 by omega with rfl|rfl
    · exact congrArg TrivSqZeroExt.fst h
    · exact congrArg TrivSqZeroExt.snd h
  exact fun h ↦ TrivSqZeroExt.ext (h 0 (by decide)) (h 1 (by decide))

def polynomials : (Polynomial ℂ ⧸ squareIdeal) ≃+* DualNumber ℂ :=
  (Ideal.quotEquivOfEq linearPart_ker.symm).trans
    (RingHom.quotientKerEquivOfSurjective linearPart_surjective)

theorem polynomials_X : polynomials (Ideal.Quotient.mk _ Polynomial.X) = ε := by
  change linearPart Polynomial.X = _
  exact TrivSqZeroExt.ext (by change (Polynomial.X : Polynomial ℂ).coeff 0 = 0; simp)
    (by change (Polynomial.X : Polynomial ℂ).coeff 1 = 1; simp)

def polynomialStalk : stalk 1 ≃+* (Polynomial ℂ ⧸ squareIdeal) :=
  double.trans polynomials.symm

theorem polynomial_parameter :
    polynomialStalk (germ 1 coordGerm) = Ideal.Quotient.mk _ Polynomial.X := by
  change polynomials.symm (double _) = _
  rw [double_apply,taylor_coord,← polynomials_X,polynomials.symm_apply_apply]

end DoublePoint

end Atlas

end ANNS.ChapterIII.ComplexGeometry
