module

public import ANNS.ChapterIII.NadelFinitePositive
public import ANNS.ChapterIII.NadelDegenerate
public import ANNS.ChapterIII.HermitianVolumeRegularity

/-! # ANNS III.2.134. Nadel coherence for psh functions on a Hermitian manifold -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {φ : X → EReal} {f : X → ℂ} {x : X} {μ : Measure X}

open Atlas ComplexTangent HodgeVolume
variable {A : Atlas X} {B : Atlas Y} {k n : ℕ}

open ChartModel Plurisubharmonic AnalyticGeometry.Exhaustion
open _root_.Metric
variable [SigmaCompactSpace X] {b : A.Pure k} (g : Fundamental.Metric b)
    {d : OpenPartialHomeomorph X (H (n+1))} (hd : A.Admits ⟨n+1,d⟩)
    {Ω : Opens (H (n+1))} {p : H (n+1)} {r R s : ℝ} {u : X → WithBot ℝ}

theorem finite_psh (h : A.PshOn u univ) (x : X) : (pshIdeal (dV g) h).FiniteAt x := by
  by_cases hn : x ∈ closure {y | u y ≠ ⊥}
  · cases k with
    | zero =>
      apply finite_isolated A (psh_admissible _ h) (isolated_of_chart (b.mem x))
      change extended (u x) ≠ ⊤
      cases u x using WithBot.recBotCoe <;> simp [extended]
    | succ k => exact finite_positive g (b.admitted x) (b.mem x) h hn
  apply finite_polar A (psh_admissible _ h)
  filter_upwards [(isClosed_closure (s := {y | u y ≠ ⊥})).isOpen_compl.eventually_mem hn] with y hy
  have hb : u y = ⊥ := Classical.byContradiction fun ha ↦ hy (subset_closure ha)
  change extended (u y) = ⊥
  rw [hb]
  rfl

theorem theorem_2_134_psh (h : A.PshOn u univ) :
    (pshIdeal (dV g) h).IsCoherent :=
  A.coherent.sub (pshIdeal (dV g) h).sub.ι ((DefiningIdeal.finite_iff _).mpr (finite_psh g h))

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
