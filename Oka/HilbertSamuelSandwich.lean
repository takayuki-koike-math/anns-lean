module

public import Oka.HilbertSamuelArtinRees
public import Oka.HilbertSamuelRightExact

/-! Bounds in a complex. The lower bound needs injectivity but no exactness in the middle. -/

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

variable [IsNoetherianRing R] [Module.Finite R W]
variable {f : V →ₗ[R] W} {g : W →ₗ[R] U}

theorem subquotient_numbers (h : FiniteBlocks I W) (f : V →ₗ[R] W)
    {p : V →ₗ[R] T} (l : f.ker ≤ p.ker) (s : Function.Surjective p) :
    ∃ k : ℕ, ∀ j ≥ k, ∀ n : ℕ, numbers I T n ≤ numbers I W (j+n) := by
  obtain ⟨k,t⟩ := correction_rank h f l s
  refine ⟨k,fun j v n => ?_⟩
  let _ := h (j+n)
  exact (t j v n).trans (Submodule.finrank_le _)

theorem lower_numbers (h : FiniteBlocks I W) (u : Function.Injective f)
    (z : ∀ x, g (f x) = 0) (s : Function.Surjective g) :
    ∃ k : ℕ, ∀ j ≥ k, ∀ n : ℕ,
      numbers I U (j+n) + numbers I V n ≤ numbers I W (j+n) := by
  have l : f.ker ≤ (LinearMap.id : V →ₗ[R] V).ker := by
    rw [LinearMap.ker_eq_bot.mpr u]
    exact bot_le
  obtain ⟨k,t⟩ := correction_rank h f l Function.surjective_id
  refine ⟨k,fun j v n => ?_⟩
  let _ := h (j+n)
  rw [← kernel_numbers h s (j+n)]
  exact Nat.add_le_add_left ((t j v n).trans
    (Submodule.finrank_mono (mapBlock_complex I z _))) _

theorem sandwich (h : FiniteBlocks I W) (l : FiniteBlocks I V)
    (u : Function.Injective f) (a : Function.Exact f g) (s : Function.Surjective g) :
    ∃ k : ℕ, ∀ n : ℕ,
      numbers I U (k+n) + numbers I V n ≤ numbers I W (k+n) ∧
      numbers I W (k+n) ≤ numbers I U (k+n) + numbers I V (k+n) := by
  obtain ⟨k,t⟩ := lower_numbers h u (fun x => (a _).mpr ⟨x,rfl⟩) s
  exact ⟨k,fun n => ⟨t k le_rfl n,upper_numbers h l a s _⟩⟩
end Oka.Grauert.HilbertSamuel
