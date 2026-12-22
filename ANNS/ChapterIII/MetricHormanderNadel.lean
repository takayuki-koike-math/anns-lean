module

public import ANNS.ChapterIII.MetricGlobalApproximation
public import ANNS.ChapterIII.SingularHormanderTheorem
public import ANNS.ChapterIII.NadelVanishing

/-! # ANNS III.2.113 and III.2.135, with the regularization input proved. -/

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
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Bidegree
open Bidegree.WithFrame Bidegree.WithFrame.Connection L2Existence
open scoped TensorProduct LinearPMap InnerProductSpace
variable {φ : X → ℝ} {q : ℕ}

/-- III.2.113. Measurable weakly closed L-valued (n,q+1) data. The
solution and both parts of (187) are simultaneous conclusions. -/
theorem theorem_2_113 (h : L.Metric)
    (hg : g.Kahler) (hφ : Fundamental.Metric.PshExhaustion A φ)
    (hc : Continuous ε) (hp : ∀ x, 0 < ε x) (hs : SingularLower g s ε)
    {w : ∀ x, Fibre g h n (q+1) x}
    (hw : MeasurableCoefficients g h w) (hz : WeaklyClosed g h w)
    (hm : Integrable (fieldMass g h s w) (dV g))
    (hi : Integrable (fun x => fieldMass g h s w x / degreeFactor (q+1) ε x) (dV g)) :
    ∃ f, Solves187 g h s ε w f :=
  Hodge.theorem_2_113 g h hg hφ hc hp hs hw hz hm hi (regularization_input g s ε)

/-- III.2.135. Positive degree vanishing for the actual multiplier ideal
and the derived sections functor of II.3.61. -/
theorem theorem_2_135 (P : HolBundle.Object A 1) {σ : P.data.SingularMetric}
    (hg : g.Kahler) (hφ : Fundamental.Metric.PshExhaustion A φ)
    (hc : Continuous ε) (hp : ∀ x, 0 < ε x) (hs : SingularLower g σ ε) :
    Cartan.PositiveVanishing
      ((Modules.tensor (σ.multiplier g).asModule).obj (Tangent.omegaWith b n P)) :=
  Hodge.theorem_2_135 g P hg hφ hc hp hs (regularization_input g σ ε)

end ANNS.ChapterIII.MetricRegularization
