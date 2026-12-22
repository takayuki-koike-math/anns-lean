module

public import ANNSUedaBridge.WeldingWeightedRule

/-! # ANNS III.3.11. Regularity of weighted derivatives after extension by zero. -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

open MeasureTheory
open ANNS.ChapterII.CauchyOperator
open ANNS.ChapterIII.Uniformization.Planar
open scoped ENNReal
variable {D : Set ℂ} {u : ℂ → ℝ}

open scoped ComplexConjugate
variable {p q p₁ p₂ q₁ q₂ : ℝ}

variable {j : ℕ} {c : ℝ}

theorem DiskControl.rule (a : DiskControl h F c) (j n : ℕ) :
    ∀ᶠ z in 𝓝 (0:ℂ),
      HasFDerivAt (weightedJet h F j (n+1)) (jetDifferential h F j n z) z := by
  filter_upwards [a.weight_zero j n,a.analytic] with z i h
  rcases lt_trichotomy z.im 0 with b|b|b
  · rw [jetDifferential_zero _ _ _ _ b.le]
    apply (hasFDerivAt_const 0 z (𝕜:=ℝ)).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds b)] with w hw
    exact ite_eq_right (not_lt.mpr (show w.im < 0 from hw).le)
  · rw [jetDifferential_zero _ _ _ _ b.le]
    exact i b
  exact jetDifferential_pos b (h b) (a.smooth.differentiable (by simp) _) j n

theorem DiskControl.weight_near (a : DiskControl h F c) (j : ℕ) :
    ∀ᶠ z in 𝓝 (0:ℂ), ContinuousAt (weightedJet h F j 0) z := by
  obtain ⟨C,_,b⟩ := a.weight_bound j 0
  filter_upwards [eventually_eventually_nhds.mpr b,a.analytic] with z v t
  rcases lt_trichotomy z.im 0 with m|m|m
  · apply (continuousAt_const (y:=(0:ℂ))).congr
    filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds m)] with w hw
    exact (ite_eq_right (not_lt.mpr (show w.im < 0 from hw).le)).symm
  · rw [ContinuousAt,show weightedJet h F j 0 z = 0 by simp [weightedJet,upperCut,m]]
    apply squeeze_zero_norm' v
    simpa [m] using! (((Complex.continuous_im.tendsto z).abs.pow (0+1)).const_mul C)
  have u := ((hol_derivatives (t m) j).continuousAt.comp (f:=F) a.smooth.continuous.continuousAt)
  apply ((vertical_smooth.continuous.continuousAt.pow (j+(0+1))).mul u).congr
  filter_upwards [open_upper.mem_nhds (show z ∈ upperSide from m)] with w hw
  exact (ite_eq_left (show 0 < w.im from hw)).symm

theorem DiskControl.weight_smooth (a : DiskControl h F c) (j n : ℕ) :
    ContDiffAt ℝ n (weightedJet h F j n) 0 := by
  induction n generalizing j with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨_,a.weight_near j,fun _ h => ContinuousAt.continuousWithinAt h⟩
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨jetDifferential h F j n,⟨_,a.rule j n,fun _ h => h⟩,?_⟩
    have l : ContDiffAt ℝ n (fderiv ℝ F) 0 :=
      a.smooth.contDiffAt.fderiv_right (by simp)
    have t : ContDiffAt ℝ n (fderiv ℝ vertical) 0 :=
      vertical_smooth.contDiffAt.fderiv_right (by simp)
    exact ((ih (j+1)).smul l).add ((contDiffAt_const.mul (ih j)).smul t)

end Welding
end
end ANNS.ChapterIII.Dynamics
