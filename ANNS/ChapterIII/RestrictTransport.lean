module

public import ANNS.ChapterIII.ScalarPullNaturality

/-! # ANNS III.2.100. Biholomorphic transport commutes with restriction to compatible open subsets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

open ANNS.ChapterIII.Jacobian PotentialCurrent

variable {F B : H n → H n} {D : Opens (H n)}

theorem pull_push (H : Biholomorphic F B U V) (H' : Biholomorphic F B Ω D)
    (hi : Ω ≤ U) (hj : D ≤ V) (η : Field (Test Ω) n) :
    pullTest H.symm (push hi η) = push hj (pullTest H'.symm η) := by
  apply includeForm_injective V
  apply evaluate_ext
  intro z hz
  rw [pullTest_apply H.symm _ hz,include_ev,ev_push,include_ev,ev_push]
  by_cases hd : z ∈ D
  · rw [← include_ev (pullTest H'.symm η),pullTest_apply H'.symm _ hd,include_ev]
  have hb : B z ∉ Ω := fun he ↦ hd (by
    have ht := H'.map he
    rw [H.right hz] at ht
    exact ht)
  rw [ev_zero η hb,map_zero,ev_zero _ hd]

theorem restrict_pull (H : Biholomorphic F B U V) (H' : Biholomorphic F B Ω D)
    (hi : Ω ≤ U) (hj : D ≤ V) (T : Field (Current V) n) :
    restrict hi (pullCurrent H T) = pullCurrent H' (restrict hj T) := by
  apply action_ext
  intro φ w
  rw [restrict_action,pullCurrent_action,pullCurrent_action,restrict_action,pull_push H H' hi hj]

theorem current_ext {S T : Field (Current U) n} (he :
    ∀ K : Set (H n),IsCompact K → K ⊆ U →
    ∃ Ω : Opens (H n),∃ hi : Ω ≤ U,K ⊆ Ω ∧ restrict hi S = restrict hi T) :
    S = T := by
  apply action_ext
  intro φ w
  obtain ⟨Ω,hi,hk,ht⟩ := he (tsupport φ) φ.hasCompactSupport φ.tsupport_subset
  let ψ : Test Ω := ⟨φ,φ.contDiff,φ.hasCompactSupport,hk⟩
  have hp : push hi (ψ ⊗ₜ[ℂ] w) = φ ⊗ₜ[ℂ] w := by
    rw [push,TensorProduct.map_tmul,LinearMap.id_apply]
    have he' : (TestFunction.monoCLM ℂ ψ : Test U) = φ :=
      TestFunction.ext fun y ↦ congrFun (extend_eq hi ψ) y
    rw [ContinuousLinearMap.coe_coe,he']
  rw [← hp,← restrict_action,← restrict_action,ht]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
