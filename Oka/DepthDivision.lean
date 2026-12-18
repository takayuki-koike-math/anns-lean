module

public import Oka.HilbertSamuelDegree
public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.KrullDimension.Regular

/-! Dividing a nonzero element by the largest possible power of a given element of the maximal ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Depth
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 198000
open RingTheory Sequence IsLocalRing
open scoped ENat Pointwise
variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
variable {M N V L : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
variable [AddCommGroup N] [Module R N] [Module.Finite R N]
variable [AddCommGroup V] [Module R V] [Module.Finite R V]
variable [AddCommGroup L] [Module R L] [Module.Finite R L]
variable {p q I : Ideal R} {n k d : ℕ} {x : R} {l : List R}

theorem primitive (h : x ∈ maximalIdeal R) {m : M} (e : m ≠ 0) :
    ∃ (k : ℕ) (v : M), x ^ k • v = m ∧ v ∉ x • (⊤ : Submodule R M) := by
  let P := fun n : ℕ => ¬ ∃ v : M, x ^ n • v = m
  have l : ∃ n, P n := by
    by_contra! g
    have a : Ideal.span {x} ≤ Ring.jacobson R := by
      rw [← Ideal.jacobson_bot]
      exact ((Ideal.span_singleton_le_iff_mem _).mpr h).trans (maximalIdeal_le_jacobson _)
    apply e
    apply (Submodule.mem_bot R).mp
    rw [← Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := M) _ a]
    apply (Submodule.mem_iInf _).mpr
    intro i
    rw [Ideal.span_singleton_pow,Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    obtain ⟨v,t⟩ := not_not.mp (g i)
    exact ⟨v,Submodule.mem_top,t⟩
  obtain ⟨k,u⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find l ≠ 0 from fun t => (show P 0 from t ▸ Nat.find_spec l)
      ⟨m,by rw [pow_zero,one_smul]⟩)
  obtain ⟨v,t⟩ := not_not.mp (Nat.find_min l (show k < Nat.find l by omega))
  refine ⟨k,v,t,fun a => ?_⟩
  obtain ⟨w,_,j⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp a
  have b := Nat.find_spec l
  rw [u] at b
  exact b ⟨w,by rw [pow_succ,mul_smul,j,t]⟩
end Oka.Grauert.Depth
