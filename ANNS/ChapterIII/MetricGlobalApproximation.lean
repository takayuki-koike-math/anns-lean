module

public import ANNS.ChapterIII.MetricCommonBound

/-! # ANNS III.2.113 and 135. Construction of the global regularization required in the singular metric estimate. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexTangent Filter Set Function Atlas HolBundle HolBundle.Presentation Bundle
open Plurisubharmonic Plurisubharmonic.Representation Plurisubharmonic.Mollifier
open MeasureTheory _root_.Metric
open scoped Topology Manifold ContDiff Classical ComplexOrder ComplexConjugate

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {L : Presentation A V 1}
    {x y : X} {n : ℕ}
open HolBundle.Presentation.Hodge
open HodgeVolume
variable {b : A.Pure n} (g : Fundamental.Metric b)
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
variable {s : L.SingularMetric} {ε : X → ℝ}

namespace Assembly

variable (a : Assembly s)

theorem vanishing_errors (hp : s.Semipositive) (hc : Continuous ε)
    (hs : SingularLower g s ε) :
    VanishingErrors g (fun j => deficit g (a.metrics j) ε) := by
  refine ⟨fun _ => deficit_cont g _ hc,fun _ => deficit_nn g _ ε,
    a.deficit_bound g hp hc,?_⟩
  filter_upwards [a.regular_ae g] with x hx
  exact a.deficit_limit g hc hs hx

theorem regularizes (hp : s.Semipositive) (hc : Continuous ε)
    (hs : SingularLower g s ε) :
    Hodge.Regularizes g s ε a.metrics (fun j => deficit g (a.metrics j) ε) :=
  ⟨a.increases g hp,a.vanishing_errors g hp hc hs,
    fun _ => deficit_lower g _ ε⟩

end Assembly

/-- The global approximation also works for a nonnegative continuous lower
bound. The Kähler and exhaustion hypotheses enter later in the L² argument. -/
theorem global_approximation (hc : Continuous ε) (hp : ∀ x, 0 ≤ ε x)
    (hs : SingularLower g s ε) :
    ∃ a δ, Hodge.Regularizes g s ε a δ := by
  have h := hs.semipositive g hp
  obtain ⟨a⟩ := assemble b s h
  exact ⟨_,_,a.regularizes g h hc hs⟩

/-- Discharges the exact input isolated in ANNS III.2.113, with no extra
geometric hypothesis and without invoking any L² existence assertion. -/
theorem regularization_input (s : L.SingularMetric) (ε : X → ℝ) :
    RegularizationInput g s ε := by
  intro _ _ hc hp hs
  exact global_approximation g hc (fun x => (hp x).le) hs

end ANNS.ChapterIII.MetricRegularization
