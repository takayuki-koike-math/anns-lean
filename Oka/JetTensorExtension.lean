module

public import Oka.JetTensorSums

/-! Existence and uniqueness by finite relations for targets annihilating a vertical power. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open TensorProduct
open scoped TensorProduct
variable {R S P C T : Type} [CommRing R] [CommRing S] [CommRing P] [CommRing C] [CommRing T]
variable (i : R →+* P) (j : S →+* P) (m : Ideal S)
variable (α : R →+* C) (β : S →+* C)

/-- Preservation of all relations at a specified level. -/
def Relations (n : ℕ) : Prop :=
  ∀ t : Finset (R × S), ∑ z ∈ t, i z.1 * j z.2 ∈ level j m n →
    ∑ z ∈ t, α z.1 * β z.2 = 0

theorem kernel {n : ℕ} (e : Relations i j m α β n) :
    RingHom.ker (toLevel i j m n) ≤ RingHom.ker (value α β) := by
  intro x hx
  obtain ⟨t,rfl⟩ := TensorProduct.exists_finset x
  rw [RingHom.mem_ker,toLevel,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,map_sum] at hx
  rw [RingHom.mem_ker,map_sum]
  exact e t hx

theorem extension (d : DenseFibre i j m) {n : ℕ} (e : Relations i j m α β n) :
    ∃ θ : P →+* C, (∀ r, θ (i r) = α r) ∧ (∀ s, θ (j s) = β s) ∧
      level j m n ≤ RingHom.ker θ := by
  let g := toLevel i j m n
  let z := (⟨value α β,kernel i j m α β e⟩ :
    {l : R ⊗[ℤ] S →+* C // RingHom.ker g ≤ RingHom.ker l})
  let q := g.liftOfSurjective (onto i j m d n) z
  let θ := q.comp (Ideal.Quotient.mk (level j m n))
  have h (x : R ⊗[ℤ] S) : θ (value i j x) = value α β x :=
    DFunLike.congr_fun (RingHom.liftOfSurjective_comp g (onto i j m d n) z) x
  refine ⟨θ,fun r => ?_,fun s => ?_,?_⟩
  · simpa only [value_left] using h (r ⊗ₜ[ℤ] 1)
  · simpa only [value_right] using h (1 ⊗ₜ[ℤ] s)
  intro p hp
  change q (Ideal.Quotient.mk (level j m n) p) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]

theorem ext (d : DenseFibre i j m) {n : ℕ} (θ φ : P →+* C)
    (l : ∀ r, θ (i r) = φ (i r)) (r : ∀ s, θ (j s) = φ (j s))
    (h : m ^ n ≤ RingHom.ker (θ.comp j)) : θ = φ := by
  have hθ : level j m n ≤ RingHom.ker θ := Ideal.map_le_iff_le_comap.mpr h
  have hφ : level j m n ≤ RingHom.ker φ := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro s hs
    change φ (j s) = 0
    rw [← r]
    exact h hs
  apply RingHom.ext
  intro p
  obtain ⟨t,e⟩ := finite_sums i j m d n p
  have k := RingHom.mem_ker.mp (hθ e)
  have k' := RingHom.mem_ker.mp (hφ e)
  simp only [map_sub,map_sum,map_mul,l,r,sub_eq_zero] at k k'
  exact k.trans k'.symm
end Oka.Grauert.JetTensor
