module

public import Oka.HilbertSamuelExactCoefficients

/-! Over a Noetherian local ring a nonzero finite module has a nonzero Hilbert polynomial at every proper ideal with finite-dimensional quotients. -/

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

omit [IsNoetherianRing R] in
theorem block_nontrivial [Nontrivial V] (e : I ≠ ⊤) (n : ℕ) :
    Nontrivial (Block I V n) := by
  apply Submodule.Quotient.nontrivial_iff.mpr
  intro l
  have t : (⊤ : Submodule R V) ≤ I^(n+1) • (⊤ : Submodule R V) := by
    intro x _
    have u : x ∈ adic I V (n+1) := by rw [l]; exact Submodule.mem_top
    exact u
  have k : I ^ (n+1) ≤ Ring.jacobson R := by
    rw [← Ideal.jacobson_bot,IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact (Ideal.pow_le_self (Nat.succ_ne_zero n)).trans (IsLocalRing.le_maximalIdeal e)
  exact top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson _ _ Module.Finite.fg_top t k)

omit [IsNoetherianRing R] in
theorem numbers_positive [Nontrivial V] (h : FiniteBlocks I V) (e : I ≠ ⊤) (n : ℕ) :
    0 < numbers I V n := by
  let _ := h n
  let _ := block_nontrivial (V := V) e n
  exact Module.finrank_pos

theorem poly_nonzero [Nontrivial V] (h : FiniteBlocks I V) (e : I ≠ ⊤) :
    poly (numbers I V) ≠ 0 := by
  intro z
  have u := numbers_law h (IsNoetherian.noetherian _)
  obtain ⟨n,t⟩ := Eventually.exists u
  rw [z,Polynomial.eval_zero] at t
  exact (Nat.cast_pos (α := ℚ) |>.mpr (numbers_positive h e n)).ne t

theorem multiplicity_positive [Nontrivial V] (h : FiniteBlocks I V) (e : I ≠ ⊤) :
    0 < multiplicity (numbers I V) :=
  (numbers_law h (IsNoetherian.noetherian _)).positive (poly_nonzero h e)
end Oka.Grauert.HilbertSamuel
