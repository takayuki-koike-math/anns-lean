module

public import Oka.JetTensorSums

/-! The canonical map from a tensor product over the scalar ring to the quotient by an extended ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open TensorProduct
open scoped TensorProduct
variable (K : Type) [CommRing K]
variable {R S P : Type} [CommRing R] [CommRing S] [CommRing P]
variable [Algebra K R] [Algebra K S]
variable (i : R →+* P) (j : S →+* P)
variable (e : ∀ z : K, i (algebraMap K R z) = j (algebraMap K S z))
variable (L : Ideal S)

variable (R) in
abbrev left : R →+* R ⊗[K] (S ⧸ L) :=
  (Algebra.TensorProduct.includeLeft : R →ₐ[K] R ⊗[K] (S ⧸ L)).toRingHom

variable (R) in
abbrev right : S →+* R ⊗[K] (S ⧸ L) :=
  (Algebra.TensorProduct.includeRight : (S ⧸ L) →ₐ[K] R ⊗[K] (S ⧸ L)).toRingHom.comp
    (Ideal.Quotient.mk L)

theorem balance (R : Type) [CommRing R] [Algebra K R] (z : K) :
    left K R L (algebraMap K R z) = right K R L (algebraMap K S z) := by
  let α := (Algebra.TensorProduct.includeLeft : R →ₐ[K] R ⊗[K] (S ⧸ L))
  let β := (Algebra.TensorProduct.includeRight : (S ⧸ L) →ₐ[K] R ⊗[K] (S ⧸ L))
  exact (α.commutes z).trans ((β.comp (Ideal.Quotient.mkₐ K L)).commutes z).symm

theorem right_kills (R : Type) [CommRing R] [Algebra K R] :
    L ≤ RingHom.ker (right K R L) := by
  intro s hs
  rw [right,RingHom.mem_ker,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr hs,map_zero]

theorem pure (r : R) (s : S) :
    left K R L r * right K R L s = r ⊗ₜ[K] (Ideal.Quotient.mk L s) := by
  change (r ⊗ₜ[K] (1 : S ⧸ L)) * ((1 : R) ⊗ₜ[K] (Ideal.Quotient.mk L s)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

abbrev descend : S ⧸ L →+* P ⧸ L.map j :=
  Ideal.quotientMap _ j Ideal.le_comap_map

def compare (e : ∀ z : K, i (algebraMap K R z) = j (algebraMap K S z)) :
    R ⊗[K] (S ⧸ L) →+* P ⧸ L.map j := by
  let u := (Ideal.Quotient.mk (L.map j)).comp i
  let _ := (u.comp (algebraMap K R)).toAlgebra
  let α : R →ₐ[K] P ⧸ L.map j := { u with commutes' := fun _ => rfl }
  let β : S ⧸ L →ₐ[K] P ⧸ L.map j := { descend j L with
    commutes' := fun z => congrArg (Ideal.Quotient.mk (L.map j)) (e z).symm }
  exact (Algebra.TensorProduct.lift α β (fun _ _ => mul_comm _ _)).toRingHom

theorem compare_mk (r : R) (s : S) :
    compare K i j L e (r ⊗ₜ[K] (Ideal.Quotient.mk L s)) =
      Ideal.Quotient.mk (L.map j) (i r * j s) :=
  (map_mul (Ideal.Quotient.mk (L.map j)) _ _).symm
end Oka.Grauert.JetTensor
