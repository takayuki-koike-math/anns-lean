module

public import ANNSUedaBridge.WeldingWeakRegularity

/-! # ANNS III.3.11. A compactly supported extension of a finite-order germ. -/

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

theorem finite_cutoff (a : ContDiffAt ℝ n F x) :
    ∃ G : ℂ → ℂ, ContDiff ℝ n G ∧ HasCompactSupport G ∧ G =ᶠ[𝓝 x] F := by
  obtain ⟨r,hr,k⟩ := Metric.mem_nhds_iff.mp (a.eventually (by simp))
  let θ : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let G : ℂ → ℂ := fun z => (θ z : ℂ) * F z
  refine ⟨G,?_,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h : z ∈ ball x r
    · have v : ContDiffAt ℝ n F z := k h
      have b : ContDiff ℝ n (fun u => (θ u:ℂ)) := Complex.ofRealCLM.contDiff.comp θ.contDiff
      exact b.contDiffAt.mul v
    have t : θ.rOut < dist z x := by
      change r/2 < _
      have l := le_of_not_gt (mt mem_ball.mpr h)
      linarith
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(continuousAt_id.dist continuousAt_const).eventually
      (lt_mem_nhds t)] with y hy
    simp only [G,θ.zero_of_le_dist (show θ.rOut < dist y x from hy).le,
      Complex.ofReal_zero,zero_mul]
  · exact θ.hasCompactSupport.mono fun z hz i => hz (by simp [G,i])
  filter_upwards [ball_mem_nhds x θ.rIn_pos] with z hz
  simp only [G,θ.one_of_mem_closedBall (ball_subset_closedBall hz),Complex.ofReal_one,one_mul]

end Welding
end
end ANNS.ChapterIII.Dynamics
