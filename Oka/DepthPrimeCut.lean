module

public import Oka.DepthSelection
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization

/-! Embedding a prime quotient in a quotient by a regular sequence of the expected length. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Depth
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 198000
open RingTheory Sequence IsLocalRing
open scoped ENat
variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
variable {M N V L : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
variable [AddCommGroup N] [Module R N] [Module.Finite R N]
variable [AddCommGroup V] [Module R V] [Module.Finite R V]
variable [AddCommGroup L] [Module R L] [Module.Finite R L]
variable {p q I : Ideal R} {n k d : ℕ} {x : R} {l : List R}

theorem embedded [p.IsPrime] (i : Ideal.ofList l ≤ p)
    (a : Sequence.IsRegular R l) (e : ringKrullDim (R ⧸ p) = d)
    (h : ringKrullDim R ≤ ((d+l.length : ℕ) : WithBot ℕ∞)) :
    ∃ f : (R ⧸ p) →ₗ[R] (R ⧸ Ideal.ofList l), Function.Injective f := by
  have b : p ∈ (Ideal.ofList l).minimalPrimes := by
    refine ⟨⟨inferInstance,i⟩,?_⟩
    intro q u t
    have := u.1
    by_contra w
    have k := prime_lt (show q < p from ⟨t,w⟩)
    rw [e] at k
    have v := (add_le_add_left (k.trans (quotient_le u.2)) (l.length : WithBot ℕ∞))
    rw [ringKrullDim_add_length_eq_ringKrullDim_of_isRegular l a] at v
    have c := v.trans h
    rw [← Nat.cast_add_one,← Nat.cast_add,Nat.cast_le] at c
    omega
  have w := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R
    (R ⧸ Ideal.ofList l)
  rw [Ideal.annihilator_quotient] at w
  exact ((isAssociatedPrime_iff_exists_injective_linearMap p _).mp (w b)).2

theorem prime_cut [p.IsPrime] (e : ringKrullDim (R ⧸ p) = d)
    (h : ringKrullDim R ≤ ((d+n : ℕ) : WithBot ℕ∞))
    (t : ((d+n : ℕ) : ℕ∞) ≤ value R R) :
    ∃ l : List R, l.length = n ∧ Ideal.ofList l ≤ p ∧ Sequence.IsRegular R l ∧
      ∃ f : (R ⧸ p) →ₗ[R] (R ⧸ Ideal.ofList l), Function.Injective f := by
  obtain ⟨l,w,a,b⟩ := select e.le t
  have i : Ideal.ofList l ≤ p := Ideal.span_le.mpr (fun _ u => a _ u)
  have g := Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal R
    (fun _ u => le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance) (a _ u)) b
  exact ⟨l,w,i,g,embedded i g e (by rwa [w])⟩
end Oka.Grauert.Depth
