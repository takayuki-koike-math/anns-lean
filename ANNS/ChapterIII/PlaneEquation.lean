module

public import ANNS.ChapterIII.DomainParametrization
public import ANNS.ChapterIII.HypersurfaceDimension
public import ANNS.ChapterIII.GermFactorization

/-! # ANNS III.2.43. Dimension and primality of the plane-curve germ cut out by one equation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

open ComplexGeometry.AnalyticGeometry.Dimension (quotient_radical_dim hol_dimension)
open scoped ENat Weierstrass
namespace Plane
variable {f : Space 2 → ℂ}

def locus (f : Space 2 → ℂ) : Set (Space 2) := {z | f z = 0}

theorem analytic (hf : AnalyticAt ℂ f 0) : AnalyticSetAt (locus f) 0 :=
  ⟨1,fun _ ↦ f,fun _ ↦ hf,Eventually.of_forall fun _ ↦ ⟨fun h _ ↦ h,fun h ↦ h 0⟩⟩

theorem ideal_locus (hf : AnalyticAt ℂ f 0) :
    ideal (locus f) 0 = (Ideal.span {ofFun f hf}).radical := by
  apply Ideal.ext
  intro u
  obtain ⟨g,hg,rfl⟩ := exists_germAt_representative u 0
  rw [mem_ideal hg]
  have e := Oka.Nullstellensatz.radical_iff (fun _ : Unit ↦ f) (fun _ ↦ hf) hg
  simpa only [Oka.Nullstellensatz.equations,Set.range_const,germAt_zero_center,forall_const,
    locus,Set.mem_ofPred_eq]
    using e.symm

theorem prime (hf : AnalyticAt ℂ f 0) (hi : Irreducible (ofFun f hf)) :
    (ideal (locus f) 0).IsPrime := by
  let := Weierstrass.theorem_1_33 (Space 2)
  have hp := Ideal.isPrime_span_singleton_of_prime hi.prime
  rw [ideal_locus hf,hp.radical]
  exact hp

theorem dimension (hf : AnalyticAt ℂ f 0) (he : f 0 = 0) (hn : ofFun f hf ≠ 0) :
    ringKrullDim (Oka.Third.LocalRing (locus f) 0) = (1:ℕ) := by
  obtain ⟨k,_,_,_,h,he'⟩ := linear_dominant (analytic hf) he
  have hk := (dimension_of_germ he').trans (dominant_dimension h)
  rw [hk]
  have hh : (k : WithBot ℕ∞) + 1 = (2 : ℕ) := by
    rw [← hk]
    unfold Oka.Third.LocalRing
    rw [ideal_locus hf,quotient_radical_dim]
    have := Weierstrass.theorem_1_32 (Space 2)
    have hu : ofFun f hf ∈ IsLocalRing.maximalIdeal (HolGerm (Space 2)) :=
      show ¬ IsUnit (ofFun f hf) from fun hu ↦ (isUnit_iff_value_ne_zero _).mp hu he
    exact (ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hn) hu).trans (hol_dimension 2)
  have h' : k + 1 = 2 := by exact_mod_cast hh
  rw [show k = 1 by omega]

end Plane

end ANNS.ChapterIII.Parametrization
