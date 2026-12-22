module

public import ANNS.ChapterIII.MetricHormanderNadel

/-! # ANNS III.2.113 and 135. The displayed estimate (187) and the derived vanishing with the canonical Borel structure. -/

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
variable {s : L.SingularMetric} {ε : X → ℝ}
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Bidegree
open Bidegree.WithFrame Bidegree.WithFrame.Connection L2Existence
open scoped TensorProduct LinearPMap InnerProductSpace
variable {φ : X → ℝ} {q : ℕ}

theorem sigma_of_exhaustion (hφ : Fundamental.Metric.PshExhaustion A φ) :
    SigmaCompactSpace X := by
  let E := fun k : ℕ => closure {x | φ x < (k:ℝ)}
  have hu : ⋃ k, E k = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨k,hk⟩ := exists_nat_gt (φ x)
    exact mem_iUnion.mpr ⟨k,subset_closure hk⟩
  exact ⟨hu ▸ isSigmaCompact_iUnion E fun k => (hφ.compact k).isSigmaCompact⟩

variable [T2Space X]

/-- The reference metric presents the measurable coefficient spaces only.
The mass is that of the singular metric, including on the right of (187). -/
theorem estimate_187 (h : L.Metric)
    (hg : g.Kahler) (hφ : Fundamental.Metric.PshExhaustion A φ)
    (hc : Continuous ε) (hp : ∀ x, 0 < ε x) (hs : SingularLower g s ε)
    (q : ℕ) :
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    letI : SigmaCompactSpace X := sigma_of_exhaustion hφ
    ∀ w : ∀ x, Fibre g h n (q+1) x,
      MeasurableCoefficients g h w → WeaklyClosed g h w →
      Integrable (fieldMass g h s w) (dV g) →
      Integrable (fun x => fieldMass g h s w x / degreeFactor (q+1) ε x) (dV g) →
      ∃ f : ∀ x, Fibre g h n q x, MeasurableCoefficients g h f ∧
        WeakDerivative g h f w ∧ Integrable (fieldMass g h s f) (dV g) ∧
        (∫ x, fieldMass g h s f x ∂dV g) ≤
          ∫ x, fieldMass g h s w x / degreeFactor (q+1) ε x ∂dV g := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : SigmaCompactSpace X := sigma_of_exhaustion hφ
  exact fun _ hw hz hm hi =>
    MetricRegularization.theorem_2_113 g h hg hφ hc hp hs hw hz hm hi

theorem nadel (P : HolBundle.Object A 1) {σ : P.data.SingularMetric}
    (hg : g.Kahler) (hφ : Fundamental.Metric.PshExhaustion A φ)
    (hc : Continuous ε) (hp : ∀ x, 0 < ε x) (hs : SingularLower g σ ε) :
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    letI : SigmaCompactSpace X := sigma_of_exhaustion hφ
    Cartan.PositiveVanishing
      ((Modules.tensor (σ.multiplier g).asModule).obj (Tangent.omegaWith b n P)) := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : SigmaCompactSpace X := sigma_of_exhaustion hφ
  exact MetricRegularization.theorem_2_135 g P hg hφ hc hp hs

end ANNS.ChapterIII.MetricRegularization
