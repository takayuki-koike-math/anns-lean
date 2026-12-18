module

public import Oka.DepthExact

/-! Prime avoidance and regular sequences inside ideals of bounded quotient dimension. -/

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

open scoped Pointwise

theorem avoid (t : ringKrullDim (R ⧸ I) < (value R M : WithBot ℕ∞)) :
    ∃ x ∈ I, IsSMulRegular M x := by
  by_contra! l
  have i : (I : Set R) ⊆ ⋃ p ∈ associatedPrimes R M, (p : Set R) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    intro x h
    have j := l x h
    rw [isSMulRegular_iff_right_eq_zero_of_smul] at j
    push Not at j
    obtain ⟨m,a,b⟩ := j
    exact ⟨m,b,a⟩
  obtain ⟨p,a,k⟩ := (Ideal.subset_union_prime_finite (associatedPrimes.finite R M)
    (f := id) 0 0 (fun p h _ _ => (show IsAssociatedPrime p M from h).isPrime)).mp i
  exact t.not_ge ((associated_bound a).trans (quotient_le k))

omit [IsNoetherianRing R] [Module.Finite R M] in
theorem cut_lower (u : IsSMulRegular M x) (h : (n : ℕ∞) + 1 ≤ value R M) :
    (n : ℕ∞) ≤ value R (QuotSMulTop x M) := by
  let f := LinearMap.lsmul R M x
  let P : Submodule R M := x • (⊤ : Submodule R M)
  have a : Function.Exact f P.mkQ := by
    apply LinearMap.exact_iff.mpr
    rw [Submodule.ker_mkQ]
    ext z
    simpa only [P,Submodule.mem_smul_pointwise_iff_exists,Submodule.mem_top,true_and]
      using (show (∃ y : M, x • y = z) ↔ z ∈ f.range from Iff.rfl)
  exact cokernel (f := f) u a P.mkQ_surjective ((le_self_add).trans h) h

theorem select (j : ringKrullDim (R ⧸ I) ≤ d) (h : ((d+n : ℕ) : ℕ∞) ≤ value R M) :
    ∃ l : List R, l.length = n ∧ (∀ x ∈ l, x ∈ I) ∧ IsWeaklyRegular M l := by
  induction n generalizing M with
  | zero => exact ⟨[],rfl,by simp,IsWeaklyRegular.nil R M⟩
  | succ n ih =>
    have a : (d : WithBot ℕ∞) < (value R M : WithBot ℕ∞) := by
      rw [← WithBot.coe_natCast,WithBot.coe_lt_coe]
      exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) h
    obtain ⟨x,v,u⟩ := avoid (lt_of_le_of_lt j a)
    rw [← Nat.add_assoc,Nat.cast_add _ 1,Nat.cast_one] at h
    obtain ⟨l,w,t,e⟩ := ih (cut_lower u h)
    exact ⟨x::l,by simp [w],List.forall_mem_cons.mpr ⟨v,t⟩,(isWeaklyRegular_cons_iff _ _ _).mpr ⟨u,e⟩⟩
end Oka.Grauert.Depth
