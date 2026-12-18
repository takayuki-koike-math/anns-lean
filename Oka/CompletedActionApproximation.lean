module

public import Oka.TraceFrameJets

/-! A scalar in the completion, represented to a chosen finite order by one element of the local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CompletedAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {K H L : Type} [CommRing K] [AddCommGroup H] [Module K H]
variable [AddCommGroup L] [Module K L] (J : Ideal K) {n m : ℕ}

open AdicCompletion

def Represents (z : AdicCompletion J K) (a : K) (n : ℕ) : Prop :=
  z.val n = (AdicCompletion.of J K a).val n

theorem represents (z : AdicCompletion J K) (n : ℕ) :
    ∃ a, Represents J z a n :=
  let ⟨a,h⟩ := Submodule.Quotient.mk_surjective _ (z.val n)
  ⟨a,h.symm⟩

variable {J} {z : AdicCompletion J K} {a : K}

theorem Represents.down (h : Represents J z a m) (e : n ≤ m) : Represents J z a n := by
  unfold Represents at *
  rw [← z.property e,h,(AdicCompletion.of J K a).property e]

theorem Represents.eval (h : Represents J z a n) :
    evalₐ J n z = Ideal.Quotient.mk _ a := by
  have w : (J ^ n • ⊤ : Ideal K) ≤ J ^ n := by simp
  rw [← evalₐ_of J n a,← factor_eval_eq_evalₐ J z w,
    ← factor_eval_eq_evalₐ J (AdicCompletion.of J K a) w]
  exact congrArg (Submodule.factor w) h

theorem Represents.action (h : Represents J z a n) (x : AdicCompletion J H) :
    (z • x).val n = a • x.val n := by
  rw [smul_eval,h]
  rfl
end Oka.Grauert.CompletedAction
