module

public import Oka.HilbertSamuelPrimeDrop

/-! The Krull dimension of the support is at most the degree of the Hilbert--Samuel polynomial. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {R V W U T : Type} [CommRing R] [Module ℂ R]
variable [AddCommGroup V] [Module R V] [Module ℂ V] [IsScalarTower ℂ R V]
variable [AddCommGroup W] [Module R W] [Module ℂ W] [IsScalarTower ℂ R W]
variable [AddCommGroup U] [Module R U] [Module ℂ U] [IsScalarTower ℂ R U]
variable [AddCommGroup T] [Module R T] [Module ℂ T] [IsScalarTower ℂ R T]
variable {I J : Ideal R} {d k n : ℕ}
variable [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R V]
variable [IsScalarTower ℂ R R] {p q : Ideal R}

omit [Module ℂ R] [IsScalarTower ℂ R R] [IsNoetherianRing R] [IsLocalRing R] in
theorem krull_le_of_decreasing {α : Type} [Preorder α] {w : α → ℕ} (s : StrictAnti w)
    (b : ∀ x, w x ≤ d) : Order.krullDim α ≤ d := by
  apply iSup_le
  intro t
  have l (k : ℕ) (h : k ≤ t.length) :
      k + w (t ⟨k,Nat.lt_succ_of_le h⟩) ≤ d := by
    induction k with
    | zero => simpa only [zero_add] using b (t ⟨0,Nat.succ_pos _⟩)
    | succ k ih =>
      have j : k ≤ t.length := le_trans (Nat.le_succ k) h
      have a := ih j
      have v := s (t.strictMono (show (⟨k,Nat.lt_succ_of_le j⟩ : Fin (t.length+1)) <
        ⟨k+1,Nat.lt_succ_of_le h⟩ from Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
      omega
  have a := l t.length le_rfl
  exact Nat.cast_le.mpr (show t.length ≤ d by omega)

theorem support_lower (h : FiniteBlocks I R) (t : FiniteBlocks I V) (e : I ≠ ⊤) :
    Module.supportDim R V ≤ (poly (numbers I V)).natDegree := by
  let w := fun P : ↥(Module.support R V) =>
    (poly (numbers I (R ⧸ P.val.asIdeal))).natDegree
  apply krull_le_of_decreasing (w := w)
  · intro P Q a
    exact prime_degree h e (show P.val.asIdeal < Q.val.asIdeal from a)
  exact fun P => degree_at_prime h t P.property
end Oka.Grauert.HilbertSamuel
