module

public import ANNSUedaBridge.WeldingSeamIntegrable

/-! # ANNS III.3.11. One-sided extension across a bounded seam with vanishing jumps. -/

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

open scoped ComplexConjugate Interval
variable {p q p₁ p₂ q₁ q₂ : ℝ}

theorem extend_across (a : ContDiffAt ℝ n h 0)
    (b : ∀ᶠ z in 𝓝 (0:ℂ), ‖f z‖ ≤ B)
    (j : ∀ᶠ p in 𝓝 (0:ℝ), NoJump f p)
    (d : ∀ᶠ z in 𝓝 (0:ℂ), z.im ≠ 0 → DifferentiableAt ℝ f z ∧ CR₂ f z = h z) :
    ∃ G : ℂ → ℂ, ContDiffAt ℝ n G 0 ∧ G =ᶠ[𝓝[upperSide] 0] f := by
  have q : ∀ᶠ z in 𝓝 (0:ℂ), NoJump f z.re :=
    (show Tendsto Complex.re (𝓝 0) (𝓝 0) by simpa using Complex.continuous_re.tendsto 0).eventually j
  obtain ⟨r,hr,w⟩ := Metric.mem_nhds_iff.mp (b.and (d.and
    (q.and (a.eventually (by simp)))))
  let W := ball (0:ℂ) (r/2)
  have u := half_pos hr
  have i : W ⊆ ball (0:ℂ) r := ball_subset_ball (half_le_self hr.le)
  have l := fun z (hz : z ∈ W) => (w (i hz)).1
  have m := fun z (hz : z ∈ W) => (w (i hz)).2.1
  have k := integrable_off (fun z hz a => (m z hz a).1) l
  have c : ContinuousOn h (closedBall 0 (r/2)) := by
    intro z hz
    exact (w (closedBall_subset_ball (half_lt_self hr) hz)).2.2.2.continuousAt.continuousWithinAt
  have s := weak_across u k ((c.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall) l m (by
      intro p hp
      simpa only [Complex.ofReal_re] using (w (i hp)).2.2.1)
  apply s.regular (ball_mem_nhds _ u) k open_upper _ a
  intro z hz
  exact (m z hz.2 (show 0 < z.im from hz.1).ne').1.continuousAt.continuousWithinAt

end Welding
end
end ANNS.ChapterIII.Dynamics
