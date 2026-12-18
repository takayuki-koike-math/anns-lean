module

public import Oka.CompletedActionUniversal

/-! Completion of a specified finite basis, with precise formulas on any order of jets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalFrame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
variable {K I H : Type} [CommRing K] [Fintype I] [AddCommGroup H] [Module K H]
variable (J : Ideal K) (e : (I → K) ≃ₗ[K] H)

open AdicCompletion

def vector : (I → AdicCompletion J K) ≃ₗ[AdicCompletion J K] AdicCompletion J H :=
  (piEquivOfFintype J (fun _ : I => K)).symm.trans (AdicCompletion.congr J e)

theorem vector_of (y : I → K) :
    vector J e (fun i => AdicCompletion.of J K (y i)) = AdicCompletion.of J H (e y) := by
  have h : piEquivOfFintype J (fun _ : I => K) (AdicCompletion.of J (I → K) y) =
      (fun i => AdicCompletion.of J K (y i)) := by
    rw [piEquivOfFintype_apply]
    funext i
    change AdicCompletion.map J (LinearMap.proj i : (I → K) →ₗ[K] K)
      (AdicCompletion.of J (I → K) y) = _
    rw [AdicCompletion.map_of]
    rfl
  rw [← h,vector,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,congr_apply,map_of]
  rfl

theorem vector_repr (z : I → AdicCompletion J K) (n : ℕ) :
    ∃ a : I → K, (∀ i, CompletedAction.Represents J (z i) (a i) n) ∧
      (vector J e z).val n = (AdicCompletion.of J H (e a)).val n := by
  let π := piEquivOfFintype J (fun _ : I => K)
  obtain ⟨w,rfl⟩ := π.surjective z
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (w.val n)
  refine ⟨a,fun i => ?_,?_⟩
  · unfold π
    rw [piEquivOfFintype_apply]
    change (AdicCompletion.map J (LinearMap.proj i : (I → K) →ₗ[K] K) w).val n = _
    rw [map_val_apply,← ha]
    rfl
  · change ((AdicCompletion.congr J e) (π.symm (π w))).val n = _
    rw [LinearEquiv.symm_apply_apply,congr_apply,map_val_apply,← ha]
    rfl
end Oka.Grauert.FormalFrame
