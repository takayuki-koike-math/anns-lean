module

public import Oka.FiniteLayerInduction

/-! A finite length module over a local ring is killed by a power of the maximal ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FiniteLayer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R : Type} [CommRing R] {A B E : Type} [AddCommGroup A] [Module R A]
variable [AddCommGroup B] [Module R B] [AddCommGroup E] [Module R E]
open scoped TensorProduct

variable [IsLocalRing R]

theorem nilpotent (h : IsFiniteLength R E) :
    ∃ n : ℕ, ∀ r ∈ maximalIdeal R ^ n, ∀ y : E, r • y = 0 := by
  let P := fun (Y : Type) [AddCommGroup Y] [Module R Y] =>
    ∃ n : ℕ, ∀ r ∈ maximalIdeal R ^ n, ∀ y : Y, r • y = 0
  refine FiniteLayer.induction P ?_ ?_ h
  · intro Y _ _ _
    exact ⟨0,fun _ _ _ => Subsingleton.elim _ _⟩
  · intro Y _ _ W e ih
    obtain ⟨n,hn⟩ := ih
    have s (a : R) (ha : a ∈ maximalIdeal R) (z : W) : a • z = 0 := by
      obtain ⟨z,rfl⟩ := e.surjective z
      rw [← map_smul]
      change e (Ideal.Quotient.mk _ a * z) = 0
      rw [(Ideal.Quotient.eq_zero_iff_mem.mpr ha),zero_mul,map_zero]
    refine ⟨n+1,?_⟩
    have i : maximalIdeal R ^ (n+1) ≤ Module.annihilator R Y := by
      rw [pow_succ']
      apply Ideal.mul_le.mpr
      intro a ha b hb
      apply Module.mem_annihilator.mpr
      intro z
      have k : b • z ∈ W := by
        apply (Submodule.Quotient.mk_eq_zero W).mp
        change W.mkQ (b • z) = 0
        rw [map_smul,hn b hb]
      rw [mul_smul]
      exact congrArg W.subtype (s a ha ⟨_,k⟩)
    exact fun _ hr => Module.mem_annihilator.mp (i hr)
end Oka.Grauert.FiniteLayer
