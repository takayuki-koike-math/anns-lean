module

public import ANNS.ChapterIII.NadelSolveRegion
public import ANNS.ChapterIII.NadelSquareTrace
public import ANNS.ChapterIII.NadelWindow

/-! # ANNS III.2.135. Removing strictness locally by adding the Euclidean square -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

open DisplayProbe
open LocalDolbeault Positivity TensorProduct




open scoped ENNReal


open _root_.ANNS.ChapterIII.ComplexGeometry.Multiplier
variable {C D : X → ℂ} {d : P.Display}


open Plurisubharmonic.PotentialCurrent LocalDolbeault.Patching
open AnalyticGeometry.Integration.Restriction


open WeightedIntegral



variable {Ω Δ : Opens (H m)} {u v : H m → ℝ} {T : DistributionColumn Ω 1}


open _root_.Metric AnalyticGeometry.Exhaustion
variable {z : H m} {ρ r R : ℝ} {U₀ : H m → WithBot ℝ}

theorem window_solvable (hz : z ∈ Δ) (hΔ : (Δ : Set _) = region z ρ)
    (hu : RepOn Ω u U₀) (hi : LocallyIntegrableOn u Ω MeasureTheory.volume)
    (hb : DominatesTrace Ω u (fun v => (OneOne.h (1:OneOne.Mat m) v v).re))
    (hr : r < R) (ht : (Δ : Set _) ⊆ ball z r) (hR : closedBall z R ⊆ Ω) : Solvable Δ u := by
  have hm := Representation.smaller_ball hi hu hb hr hR
  refine solve_on_region hz hΔ (F₀ := fun j => Mollifier.smooth (Mollifier.radius ((R-r)/2) j)
    ((closedBall z R).indicator u))
    (hu.mono (ht.trans ((ball_subset_closedBall.trans (closedBall_subset_closedBall hr.le)).trans hR)))
    ?_
  exact ⟨hm.smooth,fun j => (hm.psh j).mono ht,fun j y hy => hm.bound j y (ht hy),
    fun y hy => hm.decreases y (ht hy),hm.infimum.mono ht,fun y hy => hm.increases y (ht hy),
    ae_restrict_of_ae_restrict_of_subset ht hm.metric_limit⟩

theorem small_solvable (hi : LocallyIntegrableOn u Ω MeasureTheory.volume)
    (hp : nonnegativeTrace Ω u) (hz : z ∈ Ω) :
    ∃ Δ : Opens (H m),z ∈ Δ ∧ Δ ≤ Ω ∧ Solvable Δ u := by
  have hq := (Strict.smooth_square (n := m)).continuous
  have hi' : LocallyIntegrableOn (u+Strict.square) Ω MeasureTheory.volume :=
    hi.add (hq.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
  have hb := square_bound hi hp
  obtain ⟨w,hw⟩ := (Representation.weak_iff hi').mp (hb.nonnegative fun v =>
    (Complex.le_def.mp (h_semidef Matrix.PosSemidef.one v)).1)
  obtain ⟨R,hR,hR'⟩ := _root_.Metric.isOpen_iff.mp Ω.isOpen z hz
  obtain ⟨ρ,hρ,hρ'⟩ := small_ball isOpen_ball (mem_ball_self (x := z) (half_pos (half_pos hR)))
  let Δ : Opens (H m) := ⟨region z ρ,region_open z ρ⟩
  have hD : z ∈ Δ := by
    change distanceSq z z < ρ
    rwa [(distance_zero z z).mpr rfl]
  have hB := (closedBall_subset_ball (x := z) (half_lt_self hR)).trans hR'
  have hr := half_lt_self (half_pos hR)
  exact ⟨Δ,hD,hρ'.trans ((ball_subset_closedBall.trans
    (closedBall_subset_closedBall hr.le)).trans hB),
    (window_solvable hD rfl hw hi' hb hr hρ' hB).unshift hq⟩


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
