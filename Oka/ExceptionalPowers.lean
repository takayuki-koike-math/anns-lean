module

public import Oka.AdicMathlibTower
public import Oka.StalkModuleKrull

/-! A separated finite-dimensional module of length d over ℂ is killed by the d-th power of the defining ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] (I : Ideal R) (V : Type)
variable [AddCommGroup V] [Module R V]

abbrev filtration (n : ℕ) := I ^ n • (⊤ : Submodule R V)

theorem decreasing : Antitone (filtration I V) :=
  fun _ _ h => Submodule.smul_mono (Ideal.pow_le_pow_right h) le_rfl

variable (hs : (⨅ n, filtration I V n) = ⊥)
include hs

theorem strict (n : ℕ) (h : filtration I V n ≠ ⊥) :
    filtration I V (n+1) < filtration I V n := by
  apply lt_of_le_of_ne (decreasing I V (Nat.le_succ _))
  intro e
  have he (k : ℕ) : filtration I V (n+k) = filtration I V n := by
    induction k with
    | zero => rfl
    | succ k ih =>
      calc
        _ = I • filtration I V (n+k) := by rw [← Nat.add_assoc,filtration,pow_succ',Submodule.mul_smul]
        _ = I • filtration I V n := by rw [ih]
        _ = _ := by simpa only [filtration,pow_succ',Submodule.mul_smul] using e
  apply h
  apply le_bot_iff.mp
  rw [← hs]
  exact le_iInf fun k => (he k).symm.le.trans (decreasing I V (Nat.le_add_left _ _))

variable [Module ℂ V] [SMul ℂ R] [IsScalarTower ℂ R V] [FiniteDimensional ℂ V]

theorem power_bound (n : ℕ) (h : filtration I V n ≠ ⊥) :
    Module.finrank ℂ ((filtration I V n).restrictScalars ℂ) + n ≤ Module.finrank ℂ V := by
  induction n with
  | zero => exact Submodule.finrank_le _
  | succ n ih =>
    have hn : filtration I V n ≠ ⊥ := fun e =>
      h (le_bot_iff.mp ((decreasing I V (Nat.le_succ _)).trans e.le))
    have he := Submodule.finrank_lt_finrank_of_lt
      ((Submodule.restrictScalars_lt ℂ).mpr (strict I V hs n hn))
    exact Nat.le_trans (by omega) (ih hn)

theorem killed : filtration I V (Module.finrank ℂ V) = ⊥ := by
  by_contra h
  have e := power_bound I V hs _ h
  apply h
  apply Submodule.restrictScalars_injective ℂ R V
  rw [Submodule.restrictScalars_bot,← Submodule.finrank_eq_zero]
  omega
end Oka.Grauert.Exceptional
