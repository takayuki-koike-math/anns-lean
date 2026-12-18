module

public import Oka.DepthChain

/-! Depth is bounded by the dimension of every associated prime and every nonzero submodule. -/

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

abbrev value (R M : Type) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] :=
  IsLocalRing.depth (ModuleCat.of R M)

theorem associated_bound (a : IsAssociatedPrime p M) :
    (value R M : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  let _ : Nontrivial M := by
    by_contra! t
    exact not_isAssociatedPrime_of_subsingleton a
  let _ := a.isPrime
  rw [← codimension,value,WithBot.coe_le_coe,IsLocalRing.depth_eq_sSup_length_isRegular]
  apply sSup_le
  rintro _ ⟨l,t,h,rfl⟩
  have e := length_le a t.toIsWeaklyRegular h
  rw [← codimension,← WithBot.coe_natCast,WithBot.coe_le_coe] at e
  exact e

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem quotient_le (u : p ≤ q) : ringKrullDim (R ⧸ q) ≤ ringKrullDim (R ⧸ p) := by
  rw [ringKrullDim_quotient,ringKrullDim_quotient]
  have i : PrimeSpectrum.zeroLocus (q : Set R) ⊆ PrimeSpectrum.zeroLocus (p : Set R) :=
    fun _ h => le_trans u (show q ≤ _ from h)
  exact Order.krullDim_le_of_strictMono (Set.inclusion i) (fun _ _ h => h)

theorem submodule_bound [Nontrivial N] {f : N →ₗ[R] M} (u : Function.Injective f) :
    (value R M : WithBot ℕ∞) ≤ Module.supportDim R N := by
  obtain ⟨p,h⟩ := associatedPrimes.nonempty R N
  have t : IsAssociatedPrime p N := h
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
  apply (associated_bound (t.map_of_injective f u)).trans
  apply quotient_le
  intro r hr
  exact t.annihilator_le (Submodule.mem_annihilator.mpr (fun n _ => Module.mem_annihilator.mp hr n))

theorem zero_of_dimension (f : N →ₗ[R] M) (u : Function.Injective f)
    (a : Module.supportDim R N < (value R M : WithBot ℕ∞)) : Subsingleton N := by
  by_contra! t
  exact a.not_ge (submodule_bound u)
end Oka.Grauert.Depth
