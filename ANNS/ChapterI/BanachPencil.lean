module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-! # A neighborhood of invertible Banach operator pencils

Mathlib's convergent geometric series constructs the inverse of `e - z j`.
The domain and codomain may carry different norms, as they do for the strong
Sobolev domain and ambient L² range of an elliptic operator.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.BanachPencil

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

def perturbEquiv (e : E ≃L[ℂ] F) (j : E →L[ℂ] F) (z : ℂ)
    (hz : ‖z • (e.symm.toContinuousLinearMap.comp j)‖ < 1) : E ≃L[ℂ] F :=
  (ContinuousLinearEquiv.ofUnit (Units.oneSub (z • (e.symm.toContinuousLinearMap.comp j)) hz)).trans e

theorem perturbEquiv_apply (e : E ≃L[ℂ] F) (j : E →L[ℂ] F) (z : ℂ)
    (hz : ‖z • (e.symm.toContinuousLinearMap.comp j)‖ < 1) (u : E) :
    perturbEquiv e j z hz u=e u-z • j u := by
  change e (u-z • e.symm (j u))=_
  rw [map_sub,map_smul,ContinuousLinearEquiv.apply_symm_apply]

omit [CompleteSpace E] in
theorem exists_perturb_radius (e : E ≃L[ℂ] F) (j : E →L[ℂ] F) :
    ∃ ε : ℝ,0 < ε ∧ ∀ z : ℂ,‖z‖ < ε → ‖z • (e.symm.toContinuousLinearMap.comp j)‖ < 1 := by
  let B := e.symm.toContinuousLinearMap.comp j
  refine ⟨1/(‖B‖+1),by positivity,?_⟩
  intro z hz
  rw [norm_smul]
  have h1 : ‖z‖*(‖B‖+1) < 1 := (lt_div_iff₀ (by positivity)).mp hz
  have h2 : ‖z‖*‖B‖ ≤ ‖z‖*(‖B‖+1) := by nlinarith [norm_nonneg z]
  exact h2.trans_lt h1

theorem exists_inverse (e : E ≃L[ℂ] F) (j : E →L[ℂ] F) :
    ∃ ε : ℝ,0 < ε ∧ ∀ z : ℂ,‖z‖ < ε →
      ∃ R : F →L[ℂ] E,(∀ y,e (R y)-z • j (R y)=y) ∧ (∀ x,R (e x-z • j x)=x) := by
  obtain ⟨ε,hε,he⟩ := exists_perturb_radius e j
  refine ⟨ε,hε,fun z hz ↦ ?_⟩
  let q := perturbEquiv e j z (he z hz)
  refine ⟨q.symm.toContinuousLinearMap,?_,?_⟩
  · intro y
    rw [← perturbEquiv_apply e j z (he z hz)]
    exact q.apply_symm_apply y
  · intro x
    rw [← perturbEquiv_apply e j z (he z hz)]
    exact q.symm_apply_apply x

end ANNS.BanachPencil
