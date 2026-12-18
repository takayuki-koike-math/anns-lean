module

public import Oka.JetFlatMultiplication

/-! Reflecting a vertical ideal in the algebraic tensor product by testing the relations in its own quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetFlat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open TensorProduct IsLocalRing
open scoped TensorProduct
variable (K : Type) [Field K]
variable {R S P : Type} [CommRing R] [CommRing S] [CommRing P]
variable [Algebra K R] [Algebra K S] [Algebra S P]
variable (i : R →+* P)
variable (e : ∀ z : K, i (algebraMap K R z) = algebraMap S P (algebraMap K S z))

/-- A vertical relation test for scalar compatible pairs. -/
def Test (K : Type) [Field K] {R S P : Type} [CommRing R] [CommRing S] [CommRing P]
    [Algebra K R] [Algebra K S] [Algebra S P] (i : R →+* P) (L : Ideal S) : Prop :=
  ∀ (C : Type) [CommRing C] (α : R →+* C) (β : S →+* C),
    (∀ z : K, α (algebraMap K R z) = β (algebraMap K S z)) → L ≤ RingHom.ker β →
    ∀ t : Finset (S × R), ∑ z ∈ t, i z.2 * algebraMap S P z.1 ∈ L.map (algebraMap S P) →
      ∑ z ∈ t, α z.2 * β z.1 = 0

theorem reflect (L : Ideal S) (h : Test K i L) (x : S ⊗[K] R)
    (hx : linear K i e x ∈ L.map (algebraMap S P)) :
    x ∈ L • (⊤ : Submodule S (S ⊗[K] R)) := by
  let J := L.map (algebraMap S (S ⊗[K] R))
  let q := Ideal.Quotient.mk J
  let a : R →ₐ[K] S ⊗[K] R := Algebra.TensorProduct.includeRight
  let b : S →ₐ[K] S ⊗[K] R := Algebra.TensorProduct.includeLeft
  let α := q.comp a.toRingHom
  let β := q.comp b.toRingHom
  have k : L ≤ RingHom.ker β :=
    fun s hs => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hs)
  have t (z : K) : α (algebraMap K R z) = β (algebraMap K S z) :=
    congrArg q ((a.commutes z).trans (b.commutes z).symm)
  have p (z : S × R) : α z.2 * β z.1 = q (z.1 ⊗ₜ[K] z.2) := by
    change q ((1 : S) ⊗ₜ[K] z.2) * q (z.1 ⊗ₜ[K] (1 : R)) = _
    rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]
  obtain ⟨l,rfl⟩ := TensorProduct.exists_finset x
  have s := h _ α β t k l (by
    change multiply K i e _ ∈ _ at hx
    simpa only [map_sum,multiply_pure,mul_comm (algebraMap S P _)] using hx)
  rw [Ideal.smul_top_eq_map]
  apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
  simpa only [p,← map_sum] using s
end Oka.Grauert.JetFlat
