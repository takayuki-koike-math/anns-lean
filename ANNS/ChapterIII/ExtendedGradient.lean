module

public import ANNS.ChapterIII.ExtendedChartDerivative

/-! # ANNS III.2.107, generalizing I.8.63 (RiemannianGradient). Scalar manifold differentials, with a fixed real codomain for the operator norm
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ChapterIII.ExtendedCutoff
open Metric Manifold

open scoped Bundle ENNReal NNReal
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {M : Type*} [EMetricSpace M] [ChartedSpace G M]
local notation "I" => 𝓘(ℝ,G)
local notation "F" => TangentSpace I

variable {u v : M → ℝ} {x : M}

theorem grad_congr (h : u =ᶠ[𝓝 x] v) : grad (G := G) u x = grad (G := G) v x := by
  unfold grad
  rw [h.mfderiv_eq]
  rfl

theorem grad_const (a : ℝ) : grad (G := G) (fun _ ↦ a) x = 0 := by
  unfold grad
  rw [mfderiv_const]

theorem grad_add (hu : ContMDiffAt I 𝓘(ℝ) ∞ u x) (hv : ContMDiffAt I 𝓘(ℝ) ∞ v x) :
    grad (G := G) (u+v) x = grad (G := G) u x + grad (G := G) v x := by
  unfold grad
  rw [mfderiv_add (hu.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))]

theorem grad_chart (hu : MDifferentiableAt I 𝓘(ℝ) u x) (a : F x) :
    grad (G := G) u x a = fderiv ℝ (u ∘ (extChartAt I x).symm) (extChartAt I x x) a := by
  unfold grad mfderiv
  rw [ite_eq_left hu,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  rfl

theorem grad_mul (hu : ContMDiffAt I 𝓘(ℝ) ∞ u x) (hv : ContMDiffAt I 𝓘(ℝ) ∞ v x) :
    grad (G := G) (u*v) x = u x • grad (G := G) v x + v x • grad (G := G) u x := by
  have hd (w : M → ℝ) (h : MDifferentiableAt I 𝓘(ℝ) w x) :
      DifferentiableAt ℝ (w ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    have h' := ((mdifferentiableAt_iff _ _).mp h).2
    rw [modelWithCornersSelf_coe,range_id,differentiableWithinAt_univ] at h'
    exact h'
  have h₁ := hu.mdifferentiableAt (by simp)
  have h₂ := hv.mdifferentiableAt (by simp)
  ext a
  rw [grad_chart (h₁.mul h₂),add_apply,smul_apply,
    smul_apply,grad_chart h₁,grad_chart h₂]
  change fderiv ℝ ((u ∘ (extChartAt I x).symm) * (v ∘ (extChartAt I x).symm)) _ a = _
  rw [fderiv_mul (hd u h₁) (hd v h₂)]
  simp

end ANNS.ChapterIII.ExtendedCutoff
