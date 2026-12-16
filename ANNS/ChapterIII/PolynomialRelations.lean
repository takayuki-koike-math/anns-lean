module

public import ANNS.ChapterIII.HolomorphicStalk
public import Oka.CoefficientMatrix
public import Oka.PolynomialRelations

/-! # ANNS III.1.42. Polynomial relations in germs at every point of the product -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Holomorphic
open Filter Set
open scoped Topology
open Oka.AnalyticSheaf
open Coherence
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Opens E} {U W : Opens Ω} {p : Ω}

open scoped Classical
open Polynomial
open Oka (HolGerm germAt polynomialAt constantCoefficient)
variable {I : Type} [Fintype I] {V : Opens E}

/-- An evaluation of P on V × ℂ. Only its restriction to this domain matters. -/
def polynomialFunction (P : Polynomial (Hol V)) : E × ℂ → ℂ :=
  Oka.polynomialFamily (fun j : Fin (P.natDegree+1) ↦ repr (P.coeff j.val))

theorem coefficients_map (P : Polynomial (Hol V)) {A : Type} [CommRing A] [DecidableEq A]
    (f : Hol V →+* A) :
    ofFn (P.natDegree+1) (fun j ↦ f (P.coeff j.val)) = P.map f := by
  have e : (fun j : Fin (P.natDegree+1) ↦ f (P.coeff j.val)) =
      toFn (P.natDegree+1) (P.map f) := by
    funext j
    exact (coeff_map _ _).symm
  rw [e]
  exact ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le natDegree_map_le)

theorem polynomialFunction_apply (P : Polynomial (Hol V)) (a : V) (b : ℂ) :
    polynomialFunction P (a,b) = (P.map (eval a)).eval b := by
  unfold polynomialFunction Oka.polynomialFamily
  change (ofFn (P.natDegree+1) (fun j ↦ repr (P.coeff j.val) a.val)).eval b = _
  simp only [value]
  exact congrArg (Polynomial.eval b) (coefficients_map P (eval a))

theorem polynomialFunction_analytic (P : Polynomial (Hol V)) (a : V) (b : ℂ) :
    AnalyticAt ℂ (polynomialFunction P) (a.val,b) :=
  Oka.polynomialFamily_analytic _ _ fun _ ↦ analytic _ _ a.property

def polynomialGerm (P : Polynomial (Hol V)) (a : V) (b : ℂ) :=
  germAt (polynomialFunction P) (a.val,b) (polynomialFunction_analytic P a b)

/-- Recenter both coordinates. In particular b need not be zero. -/
theorem polynomialGerm_eq (P : Polynomial (Hol V)) (a : V) (b : ℂ) :
    polynomialGerm P a b = polynomialAt (constantCoefficient b) (P.map (atPoint a)) := by
  rw [← coefficients_map P (atPoint a)]
  exact Oka.germAt_polynomialFamily (fun j : Fin (P.natDegree+1) ↦ repr (P.coeff j.val))
    (a.val,b) (fun _ ↦ analytic _ _ a.property)

abbrev boundedRelations (P : I → Polynomial (Hol V)) (N : ℕ) (a : V) (b : ℂ) :=
  Oka.polynomialRelationsAt (fun i ↦ (P i).map (atPoint a)) N (constantCoefficient b)

theorem mem_boundedRelations_iff (P : I → Polynomial (Hol V)) (N : ℕ) (a : V)
    (b : ℂ) (g : I → HolGerm (E × ℂ)) :
    g ∈ boundedRelations P N a b ↔
      ∃ r : I → Polynomial (HolGerm E),
        (∀ i, (r i).natDegree ≤ N) ∧ (∑ i, (P i).map (atPoint a) * r i) = 0 ∧
          g = fun i ↦ polynomialAt (constantCoefficient b) (r i) := Iff.rfl

variable [FiniteDimensional ℂ E]

/-- The other columns do not need to be monic, and the bound also works
for a constant monic pivot of degree zero. -/
theorem span_polynomial_relations (P : I → Polynomial (Hol V)) {N : ℕ} (k : I)
    (hP : ∀ i, (P i).natDegree ≤ N) (hm : (P k).Monic) (hk : (P k).natDegree = N)
    (a : V) (b : ℂ) (g : I → HolGerm (E × ℂ)) :
    (∑ i, polynomialGerm (P i) a b * g i) = 0 ↔
      g ∈ Submodule.span (HolGerm (E × ℂ)) (boundedRelations P N a b) := by
  simp only [polynomialGerm_eq]
  constructor
  · exact Oka.relation_mem_span_bounded_polynomial_relations_at
      (fun i ↦ (P i).map (atPoint a)) N k (constantCoefficient b)
      (fun i ↦ natDegree_map_le.trans (hP i)) (hm.map _) ((hm.natDegree_map _).trans hk) g
  · intro h
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r,_,hr,rfl⟩ := hy
      simpa only [map_sum,map_mul,map_zero] using
        congrArg (polynomialAt (constantCoefficient b)) hr
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hx,hy,add_zero]
    | smul c y _ hy =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum,hy,mul_zero]

end ANNS.ChapterIII.Holomorphic

namespace ANNS.ChapterIII
open Holomorphic
open Oka (HolGerm)

/-- ANNS v1.2, Lemma III.1.42. Use n+1 variables and s+1 polynomials.
The assertion holds for every b in ℂ, so in particular throughout any open disc D. -/
theorem lemma_1_42 {n s N : ℕ} {V : Opens (Fin n → ℂ)}
    (P : Fin (s+1) → Polynomial (Hol V)) (hm : ∀ i, (P i).Monic)
    (hP : ∀ i, (P i).natDegree ≤ N) (hlast : (P (Fin.last s)).natDegree = N)
    (a : V) (b : ℂ) (g : Fin (s+1) → HolGerm ((Fin n → ℂ) × ℂ))
    (hg : (∑ i, polynomialGerm (P i) a b * g i) = 0) :
    g ∈ Submodule.span (HolGerm ((Fin n → ℂ) × ℂ)) (boundedRelations P N a b) :=
  (span_polynomial_relations P (Fin.last s) hP (hm _) hlast a b g).mp hg

end ANNS.ChapterIII
