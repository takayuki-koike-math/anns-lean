module

public import Oka.DepthSplitting

/-! Extending any weakly regular sequence by an element of a prescribed ideal. -/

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

theorem extend_inside (j : ringKrullDim (R ⧸ I) < d)
    (h : ((d+l.length : ℕ) : ℕ∞) ≤ value R M) (a : IsWeaklyRegular M l) :
    ∃ x ∈ I, IsWeaklyRegular M (l ++ [x]) := by
  induction l generalizing M with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at h
    have z : (d : WithBot ℕ∞) ≤ (value R M : WithBot ℕ∞) := by
      rwa [← WithBot.coe_natCast,WithBot.coe_le_coe]
    obtain ⟨x,t,u⟩ := avoid (j.trans_le z)
    exact ⟨x,t,(isWeaklyRegular_singleton_iff _ _).mpr u⟩
  | cons x l ih =>
    obtain ⟨u,b⟩ := (isWeaklyRegular_cons_iff _ _ _).mp a
    rw [List.length_cons,← Nat.add_assoc,Nat.cast_add _ 1,Nat.cast_one] at h
    obtain ⟨y,t,z⟩ := ih (cut_lower u h) b
    exact ⟨y,t,(isWeaklyRegular_cons_iff _ _ _).mpr ⟨u,z⟩⟩

omit [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M] in
theorem regular_last (h : IsWeaklyRegular M (l ++ [x])) :
    IsSMulRegular (M ⧸ (Ideal.ofList l • ⊤ : Submodule R M)) x :=
  (isWeaklyRegular_singleton_iff _ _).mp ((isWeaklyRegular_append_iff _ _ _).mp h).2
end Oka.Grauert.Depth
