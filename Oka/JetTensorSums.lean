module

public import Oka.JetTensorApproximation
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! Finite sums of pure products and surjectivity onto vertical infinitesimal neighbourhoods. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open TensorProduct
variable {R S P C T : Type} [CommRing R] [CommRing S] [CommRing P] [CommRing C] [CommRing T]
variable (i : R →+* P) (j : S →+* P) (m : Ideal S)
variable (α : R →+* C) (β : S →+* C)

open scoped TensorProduct

/-- A single ring homomorphism for evaluating finite sums of products.
Using the tensor product over the integers avoids any scalar convention. -/
def value : R ⊗[ℤ] S →+* P :=
  (Algebra.TensorProduct.lift i.toIntAlgHom j.toIntAlgHom (fun _ _ => mul_comm _ _)).toRingHom

theorem value_pair (r : R) (s : S) :
    value i j (r ⊗ₜ[ℤ] s) = i r * j s := rfl

theorem value_left (r : R) : value i j (r ⊗ₜ[ℤ] 1) = i r := by
  rw [value_pair,map_one,mul_one]

theorem value_right (s : S) : value i j (1 ⊗ₜ[ℤ] s) = j s := by
  rw [value_pair,map_one,one_mul]

abbrev level (n : ℕ) := (m ^ n).map j

theorem sums (d : DenseFibre i j m) (n : ℕ) (p : P) :
    ∃ x : R ⊗[ℤ] S, p - value i j x ∈ level j m n :=
  approximate i j m d (value i j) (fun r => ⟨_,value_left i j r⟩)
    (fun s => ⟨_,value_right i j s⟩) n p

abbrev toLevel (n : ℕ) := (Ideal.Quotient.mk (level j m n)).comp (value i j)

theorem onto (d : DenseFibre i j m) (n : ℕ) : Function.Surjective (toLevel i j m n) := by
  intro q
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨x,hx⟩ := sums i j m d n p
  exact ⟨x,(Ideal.Quotient.eq.mpr hx).symm⟩

theorem finite_sums (d : DenseFibre i j m) (n : ℕ) (p : P) :
    ∃ t : Finset (R × S), p - ∑ z ∈ t, i z.1 * j z.2 ∈ level j m n := by
  obtain ⟨x,hx⟩ := sums i j m d n p
  obtain ⟨t,rfl⟩ := TensorProduct.exists_finset x
  exact ⟨t,by simpa only [map_sum,value_pair] using hx⟩
end Oka.Grauert.JetTensor
