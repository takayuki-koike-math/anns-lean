module

public import ANNSUedaBridge.NewtonDilation
public import ANNSUedaBridge.TransferStability

/-! # ANNS III.3.13(i). Siegel linearization by successive Newton corrections. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Newton
open Schroeder SmallCycles
variable {μ z w : ℂ} {f u T : ℂ → ℂ} {r s d ε M C : ℝ} {n N : ℕ}

theorem Arithmetic.confined (a : Arithmetic μ N)
    (hd : 0 < d) (hd' : d ≤ 1/64) (b : Rotation μ f (radius d) (target N d)) :
    Transfer.Confined f (1/4-2*d) (radius d) := by
  intro n w hw
  apply mem_ball_zero_iff.mpr
  exact (a.bounded n hd hd' b (mem_ball_zero_iff.mp hw).le).trans_lt
    (by unfold radius; linarith)

theorem Arithmetic.linearize (a : Arithmetic μ N)
    (h : AnalyticAt ℂ f 0) (e : f 0 = 0) (l : deriv f 0 = μ) : ∃ g, Linearizing f μ g := by
  let d : ℝ := 1/64
  have hp : 0 < d := by norm_num [d]
  obtain ⟨δ,hδ,b⟩ := shrink h e l (by norm_num [radius,d] : radius d ≤ 1) (target_pos N hp)
  have t := (a.confined hp le_rfl b).linearizes (by norm_num [d]) (by norm_num [radius,d])
    (b.hol.differentiableOn.mono ball_subset_closedBall) b.zero (b.linear ▸ a.unit)
  rw [b.linear] at t
  obtain ⟨g,hg⟩ := t
  exact ⟨_,Schwarzian.Space.rescale_transfer hδ hg⟩
end Newton

open SmallCycles
/-- III.3.13(i). A Newton proof of III.3.10(ii). Only the uniqueness
argument uses formal comparison of the coefficients of two solutions. -/
theorem remark_3_13_i {f : ℂ → ℂ} {μ : ℂ} {θ : ℝ}
    (ha : AnalyticAt ℂ f 0) (hz : f 0 = 0)
    (hd : deriv f 0 = μ) (hθ : ANNS.ChapterI.Diophantine θ)
    (he : μ = Complex.exp ((2 * Real.pi * θ:ℝ) * Complex.I)) :
    ∃ h, Linearizing f μ h ∧ ∀ k, Linearizing f μ k → k =ᶠ[𝓝 0] h := by
  rw [← rot_real] at he
  rw [he] at hd ⊢
  obtain ⟨_,a⟩ := Newton.arithmetic hθ
  obtain ⟨g,hg⟩ := a.linearize ha hz hd
  obtain ⟨_,v⟩ := Schroeder.divisors hθ
  obtain ⟨_,p⟩ := ha
  exact ⟨g,hg,fun _ hk => Schroeder.unique p hz hd v.nonresonant hk hg⟩
end
end ANNS.ChapterIII.Dynamics
