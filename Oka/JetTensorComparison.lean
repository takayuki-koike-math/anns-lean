module

public import Oka.JetTensorCompare

/-! Injectivity from relations and surjectivity from finite approximation for the quotient comparison. -/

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

theorem compare_sum {I : Type} (t : Finset I) (r : I → R) (s : I → S) :
    compare K i j L e (∑ z ∈ t, r z ⊗ₜ[K] (Ideal.Quotient.mk L (s z))) =
      Ideal.Quotient.mk (L.map j) (∑ z ∈ t, i (r z) * j (s z)) := by
  simp only [map_sum,compare_mk]

theorem compare_surjective (m : Ideal S) (d : DenseFibre i j m) {n : ℕ}
    (l : m ^ n ≤ L) : Function.Surjective (compare K i j L e) := by
  intro q
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨t,ht⟩ := finite_sums i j m d n p
  refine ⟨_,(compare_sum K i j e L t Prod.fst Prod.snd).trans ?_⟩
  exact (Ideal.Quotient.eq.mpr (Ideal.map_mono (f := j) l ht)).symm

theorem compare_injective
    (h : ∀ {I : Type} (t : Finset I) (r : I → R) (s : I → S),
      ∑ z ∈ t, i (r z) * j (s z) ∈ L.map j →
      ∑ z ∈ t, left K R L (r z) * right K R L (s z) = 0) :
    Function.Injective (compare K i j L e) := by
  have k (q : R ⊗[K] (S ⧸ L)) (hq : compare K i j L e q = 0) : q = 0 := by
    obtain ⟨t,rfl⟩ := TensorProduct.exists_finset q
    choose v hv using (Ideal.Quotient.mk_surjective (I := L))
    let s (z : R × (S ⧸ L)) := v z.2
    have hs (z : R × (S ⧸ L)) : Ideal.Quotient.mk L (s z) = z.2 := hv _
    have m := compare_sum K i j e L t Prod.fst s
    simp only [hs] at m
    have a := h t Prod.fst s (Ideal.Quotient.eq_zero_iff_mem.mp (m.symm.trans hq))
    simpa only [pure,hs] using a
  exact fun p q t => sub_eq_zero.mp (k _ (by rw [map_sub,t,sub_self]))
end Oka.Grauert.JetTensor
