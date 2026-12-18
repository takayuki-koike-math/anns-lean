module

public import Oka.FormalDetectionAlgebra

/-! Coordinate formula for completing a map out of a finite free module and comparing with a second linear presentation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalDetection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {K I H : Type} [CommRing K] [Fintype I] [AddCommGroup H] [Module K H]
variable (J : Ideal K)

abbrev input (I : Type) [Fintype I] :=
  FormalFrame.vector J (LinearEquiv.refl K (I → K))

theorem input_single (i : I) :
    input J I (Pi.single i 1) =
      AdicCompletion.of J (I → K) (Pi.single i 1) := by
  have h : (fun j => AdicCompletion.of J K ((Pi.single i 1 : I → K) j)) =
      (Pi.single i 1 : I → AdicCompletion J K) := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [Pi.single_eq_same]
      rfl
    · simp [h]
  rw [← h]
  exact FormalFrame.vector_of J (LinearEquiv.refl K (I → K)) _

variable {W : Type} [AddCommGroup W] [Module (AdicCompletion J K) W]
variable (v : (I → K) →ₗ[K] H)
variable (g : AdicCompletion J H ≃ₗ[AdicCompletion J K] W)
variable (w : I → W) (e : ∀ i, g (AdicCompletion.of J H (v (Pi.single i 1))) = w i)

include e in
theorem factor :
    ⇑(Fintype.linearCombination (AdicCompletion J K) w) =
      ⇑g ∘ ⇑(AdicCompletion.map J v) ∘ ⇑(input J I) := by
  funext z
  let f := g.toLinearMap.comp ((AdicCompletion.map J v).comp (input J I).toLinearMap)
  have h (i : I) : f (Pi.single i 1) = w i := by
    change g (AdicCompletion.map J v (input J I (Pi.single i 1))) = w i
    rw [input_single,AdicCompletion.map_of]
    exact e i
  have t : z = ∑ i, z i • Pi.single i (1 : AdicCompletion J K) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,apply_ite]
  change Fintype.linearCombination _ w z = f z
  rw [Fintype.linearCombination_apply]
  conv => rhs; rw [t]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => ((f.map_smul _ _).trans
    (congrArg (z i • ·) (h i))).symm
end Oka.Grauert.FormalDetection
