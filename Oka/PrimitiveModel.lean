module

public import Oka.AnalyticPolynomial

/-! A primitive hypersurface equation, together with rational formulae for regular functions. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {Z S T : Set V} {a : V} {π : V → B} {f g : V → ℂ}
open HolGerm Weak
variable {t : V → ℂ} {n : ℕ} {c : Fin (n+1) → B → ℂ}

theorem present_domain {R A : Type} [CommRing R] [CommRing A] [IsDomain R] [IsDomain A]
    [CharZero R] [IsIntegrallyClosed R] (r : R →+* A) (hr : Function.Injective r)
    (hf : letI := r.toAlgebra; Module.Finite R A) :
    ∃ (t : A) (P : R[X]), P.Monic ∧ 0 < P.natDegree ∧
      resultant P (derivative P) P.natDegree (P.natDegree-1) ≠ 0 ∧
      (∀ Q : R[X], Q.eval₂ r t = 0 ↔ P ∣ Q) ∧
      ∀ s : A, ∃ d : R, d ≠ 0 ∧ ∃ Q : R[X], r d * s = Q.eval₂ r t := by
  let := r.toAlgebra
  have : Module.Finite R A := hf
  have hi : Function.Injective (algebraMap R A) := hr
  have : Module.IsTorsionFree R A := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  obtain ⟨t,ht⟩ := primitive_element hi
  have hh := IsIntegral.of_finite R t
  refine ⟨t,minpoly R t,minpoly.monic hh,minpoly.natDegree_pos hh,minpoly_resultant hi t,?_,?_⟩
  · intro Q
    simpa only [aeval_def,RingHom.algebraMap_toAlgebra] using minpoly.isIntegrallyClosed_dvd_iff hh Q
  · simpa only [aeval_def,RingHom.algebraMap_toAlgebra] using ht

/-- An arbitrary extra nonzero germ on a component can be avoided by removing
a divisor on the base. -/
theorem scalar_divisor {R A : Type} [CommRing R] [CommRing A] [IsDomain R] [IsDomain A]
    (r : R →+* A) (hf : letI := r.toAlgebra; Module.Finite R A) {x : A} (hx : x ≠ 0) :
    ∃ d : R, d ≠ 0 ∧ ∃ u : A, r d = x * u := by
  let := r.toAlgebra
  have : Module.Finite R A := hf
  exact (IsAlgebraic.of_finite R x).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hx)

structure PrimitiveModel (π : V → B) (Z : Set V) (a : V) (t : V → ℂ)
    (c : Fin (n+1) → B → ℂ) : Prop where
  hol : AnalyticAt ℂ t a
  cover : SimpleCover c (branch c) 0
  contains : ∀ᶠ z in 𝓝 a, z ∈ Z → graph π t z ∈ hypersurface c
  test : ∀ r : Fin (n+1) → B → ℂ, (∀ i, AnalyticAt ℂ (r i) 0) →
    (∀ᶠ z in 𝓝 a, z ∈ Z → polynomialFamily r (graph π t z) = 0) →
      ∀ᶠ x in 𝓝 (0 : B), family c x ∣ family r x
  rational : ∀ f : V → ℂ, AnalyticAt ℂ f a →
    ∃ (d : HolGerm B) (A : B × ℂ → ℂ), d ≠ 0 ∧ AnalyticAt ℂ A (0,t a) ∧
      ∀ᶠ z in 𝓝 a, z ∈ Z → d.representative (π z) * f z = A (graph π t z)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]

theorem Dominant.primitive (h : Dominant π Z a) (hp : (ideal Z a).IsPrime) :
    ∃ (t : V → ℂ) (n : ℕ) (c : Fin (n+1) → B → ℂ), PrimitiveModel π Z a t c := by
  have : CharZero (HolGerm B) := (HolGerm.value (V := B)).charZero
  have := integrally_closed B
  have : IsDomain (LocalRing Z a) := (Ideal.Quotient.isDomain_iff_prime _).mpr hp
  obtain ⟨s,P,hm,hn,hd,he,hr⟩ := present_domain h.induced h.injective h.module_finite
  obtain ⟨t,ht,rfl⟩ := residue_surj s
  obtain ⟨c,hc,hct,hP⟩ := form_lift hm
  have hb : ∃ᶠ x in 𝓝 (0 : B), branch c x ≠ 0 := by
    by_contra! hz
    apply hd
    have hz' := (germ_zero_iff (branch_analytic hc)).mpr hz
    rw [branch_germ hc,hP] at hz'
    exact hz'
  refine ⟨t,_,c,⟨ht,⟨hn,hct,hc,branch_analytic hc,hb,Eventually.of_forall fun _ => id⟩,?_,?_,?_⟩⟩
  · rw [← h.family_zero ht hc,hP,he]
  · intro r ha hv
    have hh := (he _).mp ((h.family_zero ht ha).mpr hv)
    simpa only [form_map] using poly_dvd_near (dvd_trans (dvd_of_eq hP) hh)
  · intro u hu
    obtain ⟨d,hd',Q,hQ⟩ := hr (residue Z a (germAt u a hu))
    obtain ⟨A,hA,hAe⟩ := h.scalar_rep ht hu hQ
    exact ⟨d,A,hd',hA,hAe⟩

theorem Dominant.avoid (h : Dominant π Z a) (hp : (ideal Z a).IsPrime)
    (hf : AnalyticAt ℂ f a) (hn : germAt f a hf ∉ ideal Z a) :
    ∃ d : HolGerm B, d ≠ 0 ∧ ∀ᶠ z in 𝓝 a, z ∈ Z → d.representative (π z) ≠ 0 → f z ≠ 0 := by
  have : IsDomain (LocalRing Z a) := (Ideal.Quotient.isDomain_iff_prime _).mpr hp
  have hx : residue Z a (germAt f a hf) ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hn
  obtain ⟨d,hd,u,hu⟩ := scalar_divisor h.induced h.module_finite hx
  obtain ⟨g,hg,rfl⟩ := residue_surj u
  rw [h.rep,← map_mul] at hu
  have he := (residue_eq (Z := Z)
    (d.representative_analytic.comp_of_eq h.hol h.center) (hf.mul hg)).mp hu
  refine ⟨d,hd,?_⟩
  filter_upwards [he] with z hz hs hne he'
  exact hne ((hz hs).trans (by simp [he']))

end Oka.Third
