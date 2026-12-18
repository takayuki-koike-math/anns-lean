module

public import Oka.FormalDetectionLocus

/-! Approximation of a finite tuple of formal classes by actual module elements to a prescribed order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalFree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {K I H : Type} [CommRing K] [Fintype I] [AddCommGroup H] [Module K H]
variable (J : Ideal K) (w : I → AdicCompletion J H) (v : I → H) {n m : ℕ}

def Matches (n : ℕ) : Prop :=
  ∀ i, (w i).val n = (AdicCompletion.of J H (v i)).val n

omit [Fintype I] in
theorem approximate (n : ℕ) : ∃ v, Matches J w v n := by
  choose v hv using fun i => Submodule.Quotient.mk_surjective _ ((w i).val n)
  exact ⟨v,fun i => (hv i).symm⟩

omit [Fintype I] in
theorem down (t : Matches J w v m) (e : n ≤ m) : Matches J w v n := by
  intro i
  rw [← (w i).property e,t i,(AdicCompletion.of J H (v i)).property e]

theorem compare (t : Matches J w v n) (z : I → AdicCompletion J K) :
    ∃ a : I → K,
      (Fintype.linearCombination (AdicCompletion J K) w z).val n =
        (AdicCompletion.of J H (Fintype.linearCombination K v a)).val n := by
  choose a ha using fun i => CompletedAction.represents J (z i) n
  refine ⟨a,?_⟩
  change AdicCompletion.eval J H n (Fintype.linearCombination (AdicCompletion J K) w z) =
    AdicCompletion.eval J H n (AdicCompletion.of J H (Fintype.linearCombination K v a))
  rw [Fintype.linearCombination_apply,Fintype.linearCombination_apply,
    map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(AdicCompletion.of J H).map_smul (a i) (v i),
    (AdicCompletion.eval J H n).map_smul (a i) _]
  exact ((ha i).action (w i)).trans (congrArg (a i • ·) (t i))
end Oka.Grauert.FormalFree
