module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Tactic.Ring

/-! A primitive element in the finite domain, with scalar denominators over the ground ring. -/

@[expose] public section
noncomputable section
open Set Polynomial
open scoped Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {R S K L : Type} [CommRing R] [CommRing S] [Algebra R S]
variable [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra R L]
  [Algebra S L] [IsFractionRing S L] [Algebra K L] [IsScalarTower R K L] [IsScalarTower R S L]

theorem finite_sum_span {M : Type} [AddCommGroup M] [Module R M] {n : ℕ} (v : Fin n → M)
    (h : ∀ x, ∃ c : Fin n → R, ∑ i, c i • v i = x) : Module.Finite R M := by
  have e : Submodule.span R (range v) = ⊤ := eq_top_iff.mpr
    (fun x _ => (Submodule.mem_span_range_iff_exists_fun R).mpr (h x))
  exact Module.Finite.of_fg_top (e ▸ Submodule.fg_span (R := R) (finite_range v))

variable [IsDomain R] [IsDomain S] [Module.Finite R S]

theorem scalar_multiple (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain R] [IsDomain S] [Algebra R L] [Algebra S L] [IsFractionRing S L]
    [IsScalarTower R S L] [Module.Finite R S] (x : L) :
    ∃ r : R, r ≠ 0 ∧ ∃ t : S, algebraMap R L r * x = algebraMap S L t := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective S x
  obtain ⟨r,hr,u,hu⟩ := (IsAlgebraic.of_finite R b).exists_ne_zero_dvd hb
  have hn : algebraMap S L b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  refine ⟨r,hr,u*a,?_⟩
  rw [IsScalarTower.algebraMap_apply R S L,hu,map_mul,map_mul,mul_comm _ (algebraMap S L u),
    mul_assoc,mul_div_cancel₀ _ hn]

omit [IsFractionRing R K] in
theorem finite_fields (h : Function.Injective (algebraMap R S)) : FiniteDimensional K L := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := S)
  apply finite_sum_span (fun i => algebraMap S L (v i))
  intro x
  obtain ⟨r,hr,t,ht⟩ := scalar_multiple R S x
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun R (v := v) (x := t)).mp (by rw [hv]; trivial)
  have hn : algebraMap R L r ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R S L]
    exact ((map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr
      ((map_ne_zero_iff _ h).mpr hr))
  refine ⟨fun i => algebraMap R K (a i) / algebraMap R K r,?_⟩
  apply mul_left_cancel₀ hn
  rw [ht,← ha,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Algebra.smul_def,map_mul,map_div₀,← IsScalarTower.algebraMap_apply,← mul_assoc,
    mul_div_cancel₀ _ hn]

omit [IsDomain S] [IsFractionRing S L] [Module.Finite R S] in
theorem denom_adjoin {α : L} {r : R} (hr : r ≠ 0) {t : S}
    (he : algebraMap R L r * α = algebraMap S L t)
    {x : L} (hx : x ∈ Algebra.adjoin K {α}) :
    ∃ d : R, d ≠ 0 ∧ ∃ f : R[X], algebraMap R L d * x = algebraMap S L (aeval t f) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨r,hr,X,by rw [aeval_X,he]⟩
  | algebraMap k =>
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R k
    have hn : algebraMap R K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    exact ⟨b,nonZeroDivisors.ne_zero hb,C a,by
      rw [aeval_C,IsScalarTower.algebraMap_apply R K L,← map_mul,mul_div_cancel₀ _ hn,
        ← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply R S L]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,f,hf⟩ := hx
    obtain ⟨b,hb,g,hg⟩ := hy
    refine ⟨a*b,mul_ne_zero ha hb,C b*f + C a*g,?_⟩
    simp only [map_add,map_mul,aeval_C,← IsScalarTower.algebraMap_apply,← hf,← hg]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a,ha,f,hf⟩ := hx
    obtain ⟨b,hb,g,hg⟩ := hy
    refine ⟨a*b,mul_ne_zero ha hb,f*g,?_⟩
    simp only [map_mul,← hf,← hg]
    ring

theorem primitive_element [CharZero R] (h : Function.Injective (algebraMap R S)) :
    ∃ t : S, ∀ u : S, ∃ d : R, d ≠ 0 ∧ ∃ f : R[X], algebraMap R S d * u = aeval t f := by
  let K := FractionRing R
  let L := FractionRing S
  have hi : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R S L]
    exact (IsFractionRing.injective S L).comp h
  let : Algebra K L := (IsFractionRing.lift hi).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := L) (fun x =>
    (IsFractionRing.lift_algebraMap (K := K) hi x).symm)
  have : FiniteDimensional K L := finite_fields h
  obtain ⟨α,hα⟩ := Field.exists_primitive_element K L
  obtain ⟨r,hr,t,ht⟩ := scalar_multiple R S α
  refine ⟨t,fun u => ?_⟩
  have hu : algebraMap S L u ∈ Algebra.adjoin K {α} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsAlgebraic.of_finite K α),hα]
    trivial
  obtain ⟨d,hd,f,hf⟩ := denom_adjoin hr ht hu
  refine ⟨d,hd,f,IsFractionRing.injective S L ?_⟩
  rw [map_mul,← IsScalarTower.algebraMap_apply,hf]

theorem sep_resultant {D F : Type} [CommRing D] [Field F] [CharZero F]
    {P : D[X]} (hm : P.Monic) (r : D →+* F) (hs : (P.map r).Separable) :
    resultant P (derivative P) P.natDegree (P.natDegree-1) ≠ 0 := by
  have hdeg := hm.natDegree_map r
  have hsep : IsUnit (resultant (P.map r) (derivative (P.map r))
      (P.map r).natDegree (derivative (P.map r)).natDegree) :=
    (isUnit_resultant_iff_isCoprime (g := derivative (P.map r)) (hm.map r)).mpr hs
  rw [natDegree_derivative,hdeg,derivative_map,resultant_map_map] at hsep
  exact fun eq => hsep.ne_zero ((congrArg r eq).trans (map_zero r))

theorem minpoly_resultant [CharZero R] [IsIntegrallyClosed R]
    (h : Function.Injective (algebraMap R S)) (t : S) :
    let P := minpoly R t
    resultant P (derivative P) P.natDegree (P.natDegree-1) ≠ 0 := by
  let K := FractionRing R
  let L := FractionRing S
  have hi : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R S L]
    exact (IsFractionRing.injective S L).comp h
  let : Algebra K L := (IsFractionRing.lift hi).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := L) (fun x =>
    (IsFractionRing.lift_algebraMap (K := K) hi x).symm)
  have : FiniteDimensional K L := finite_fields h
  have ht := IsIntegral.of_finite R t
  let P := minpoly R t
  let Q := P.map (algebraMap R K)
  have hq : Q.Separable := by
    unfold Q P
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions K L ht]
    exact Algebra.IsSeparable.isSeparable K _
  exact sep_resultant (minpoly.monic ht) (algebraMap R K) hq

end Oka.Third
