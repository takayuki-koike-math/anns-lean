module

public import Oka.TraceContinuityUniqueness

/-! Extend a linear map to a target killed by some power using a single evaluation of the completion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceContinuity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {A V W : Type} [CommRing A] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
variable {I : Ideal A} {n : ℕ} (fg : I.FG) (h : I^n ≤ Module.annihilator A W)

def extendAt (v : V →ₗ[A] W) (h : I^n ≤ Module.annihilator A W) :
    AdicCompletion I V →ₗ[A] W :=
  (Submodule.liftQ _ v (show I^n • (⊤ : Submodule A V) ≤ LinearMap.ker v by
    rw [Submodule.smul_le]
    intro a ha x _
    rw [LinearMap.mem_ker,map_smul]
    exact Module.mem_annihilator.mp (h ha) (v x))).comp (AdicCompletion.eval I V n)

theorem extendAt_of (v : V →ₗ[A] W) (x : V) :
    extendAt v h (AdicCompletion.of I V x) = v x := rfl

def extend (v : V →ₗ[A] W) (t : ∃ n : ℕ, I^n ≤ Module.annihilator A W) :
    AdicCompletion I V →ₗ[A] W :=
  extendAt v t.choose_spec

theorem extend_of (v : V →ₗ[A] W) (t : ∃ n : ℕ, I^n ≤ Module.annihilator A W) (x : V) :
    extend v t (AdicCompletion.of I V x) = v x := rfl

include fg in
theorem extend_unique (v : V →ₗ[A] W) (t : ∃ n : ℕ, I^n ≤ Module.annihilator A W) :
    ∃! a : AdicCompletion I V →ₗ[A] W, ∀ x, a (AdicCompletion.of I V x) = v x :=
  ⟨extend v t,extend_of v t,fun a e => ext fg t.choose_spec a (extend v t)
    (fun x => (e x).trans (extend_of v t x).symm)⟩
end Oka.Grauert.TraceContinuity
