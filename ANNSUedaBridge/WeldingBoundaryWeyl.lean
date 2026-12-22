module

public import ANNSUedaBridge.WeldingFiniteCutoff

/-! # ANNS III.3.11. One-sided regularity from a weak Cauchy–Riemann equation. -/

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

/-- Finite regularity up to a cut. No regularity of f is required on
the cut itself, and no derivative bound on either side is assumed. -/
theorem SolvesOn.regular (a : SolvesOn f h D) (m : D ∈ 𝓝 x)
    (i : IntegrableOn f D) (s : IsOpen U) (c : ContinuousOn f (U ∩ D))
    (t : ContDiffAt ℝ n h x) :
    ∃ F : ℂ → ℂ, ContDiffAt ℝ n F x ∧ F =ᶠ[𝓝[U] x] f := by
  obtain ⟨G,b,k,e⟩ := finite_cutoff t
  obtain ⟨r,hr,v⟩ := Metric.mem_nhds_iff.mp (inter_mem m e)
  let W := ball x r
  have u : W ⊆ D := fun _ hy => (v hy).1
  have d : EqOn G h W := fun _ hy => (v hy).2
  have w : ContDiff ℝ n (solveCR G) := solveCR_smooth (N:=(n : ℕ∞)) b k
  have j : IntegrableOn (solveCR G) W :=
    (w.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  obtain ⟨g,l,y⟩ := (a.localize u d).difference (solveCR_weak b.continuous k W) isOpen_ball
    (i.mono_set u) j s (c.mono (inter_subset_inter_right _ u)) w.continuous.continuousOn
  have z : AnalyticAt ℝ g x := (l x (mem_ball_self hr)).restrictScalars
  refine ⟨g + solveCR G,z.contDiffAt.add w.contDiffAt,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with z hz q
  exact y ⟨hz,q⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
