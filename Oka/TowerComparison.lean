module

public import Oka.LinearTower

/-! Pass a levelwise linear isomorphism of inverse systems to the submodules of compatible sequences. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Tower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {E F : ℕ → Type}
variable [∀ n, AddCommGroup (E n)] [∀ n, AddCommGroup (F n)]
variable [∀ n, Module ℂ (E n)] [∀ n, Module ℂ (F n)]
variable {t : Transitions E} {s : Transitions F}


def liftEquiv (u : ∀ n, E n ≃ₗ[ℂ] F n)
    (e : ∀ k n x, s k n (u (k+n) x) = u n (t k n x)) : limit t ≃ₗ[ℂ] limit s :=
  equiv (fun n => (u n).toLinearMap) e (fun n => (u n).injective)
    (fun y n => (u n).surjective (y.val n))

theorem liftEquiv_apply (u : ∀ n, E n ≃ₗ[ℂ] F n)
    (e : ∀ k n x, s k n (u (k+n) x) = u n (t k n x)) (x : limit t) (n : ℕ) :
    (liftEquiv u e x).val n = u n (x.val n) := rfl

end Oka.Grauert.Tower
