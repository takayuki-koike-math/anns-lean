module

public import ANNS.ChapterI.CarlemanJetNorm
public import ANNS.ChapterI.CarlemanLowerCorrection

/-! # The scalar-principal estimate implies the local real system bound
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Carleman
open Metric

variable {n : ℕ} {a : Mat n} {u v φ : Scalar n} {Y Z : Vec n} {x : X n}
variable {ι : Type*} [Fintype ι] {f : ι → Scalar n} {K H B s τ : ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F ≃L[ℝ] (ι → ℝ)) {g : X n → F}


def PrincipalBound (a : Mat n) (g : X n → F) (K : ℝ) (x : X n) :=
  ‖UniqueContinuation.principal (Pi.basisFun ℝ (Fin n)) (fun y i k ↦ a i k y) g x‖ ≤
    K * (‖g x‖ + ‖fderiv ℝ g x‖)

theorem local_of_principal (ha : Regular a) (hp : Positive a x) (hg : ContDiff ℝ ∞ g)
    (hk : 0 < K) (h : ∀ᶠ y in 𝓝 x,PrincipalBound a g K y) :
    LocalBound (parts e g) x := by
  let D := ((1+n) * ‖e.symm.toContinuousLinearMap‖)
  let C := correction a x + 1 + ‖e.toContinuousLinearMap‖ * K * D
  refine ⟨a,Fintype.card ι * C^2,ha,hp,by positivity,
    Eventually.of_forall (fun _ i ↦ (parts_smooth e hg i).contDiffAt),?_⟩
  filter_upwards [h,(continuous_correction ha).continuousAt.eventually
    (gt_mem_nhds (lt_add_one (correction a x)))] with y hy hy'
  let T := UniqueContinuation.principal (Pi.basisFun ℝ (Fin n)) (fun y i k ↦ a i k y) g y
  have hb : ‖T‖ ≤ K * (D * amplitude (parts e g) y) :=
    le_trans hy (mul_le_mul_of_nonneg_left (jet_bound e hg y) hk.le)
  apply of_op_bound
  intro j
  have hp' : |proj e j T| ≤ ‖e.toContinuousLinearMap‖ * (K * (D * amplitude (parts e g) y)) := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (e T) j).trans ((e.toContinuousLinearMap.le_opNorm T).trans
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
  rw [op_parts e ha hg]
  refine (abs_add_le _ _).trans ?_
  have h₁ := (lower_bound a (parts e g) y j).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hy') (Real.sqrt_nonneg _))
  unfold C
  rw [add_mul,mul_assoc,mul_assoc]
  exact add_le_add h₁ hp'

end ANNS.Carleman
