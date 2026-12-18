module

public import Oka.JetFlatCriterion
public import Oka.JetTensorSums

/-! The first-factor multiplication map from the algebraic tensor product as a linear approximation over the other factor. -/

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

def multiply (e : ∀ z : K, i (algebraMap K R z) = algebraMap S P (algebraMap K S z)) :
    S ⊗[K] R →+* P := by
  let _ := ((algebraMap S P).comp (algebraMap K S)).toAlgebra
  let u : S →ₐ[K] P := { algebraMap S P with commutes' := fun _ => rfl }
  let v : R →ₐ[K] P := { i with commutes' := e }
  exact (Algebra.TensorProduct.lift u v (fun _ _ => mul_comm _ _)).toRingHom

theorem multiply_pure (s : S) (r : R) :
    multiply K i e (s ⊗ₜ[K] r) = algebraMap S P s * i r := rfl

theorem multiply_scalar (s : S) :
    multiply K i e (algebraMap S (S ⊗[K] R) s) = algebraMap S P s := by
  change multiply K i e (s ⊗ₜ[K] (1 : R)) = _
  rw [multiply_pure,map_one,mul_one]

def linear (e : ∀ z : K, i (algebraMap K R z) = algebraMap S P (algebraMap K S z)) :
    S ⊗[K] R →ₗ[S] P where
  toFun := multiply K i e
  map_add' := map_add _
  map_smul' s p := by
    change multiply K i e (s • p) = s • multiply K i e p
    rw [Algebra.smul_def,map_mul,multiply_scalar,Algebra.smul_def]

theorem approx (m : Ideal S) (h : JetTensor.DenseFibre i (algebraMap S P) m)
    (n : ℕ) (p : P) :
    ∃ x, p - linear K i e x ∈ (m ^ n).map (algebraMap S P) := by
  apply JetTensor.approximate _ _ _ h (multiply K i e)
  · exact fun r => ⟨(1 : S) ⊗ₜ[K] r,by rw [multiply_pure,map_one,one_mul]⟩
  exact fun s => ⟨_,multiply_scalar K i e s⟩
end Oka.Grauert.JetFlat
