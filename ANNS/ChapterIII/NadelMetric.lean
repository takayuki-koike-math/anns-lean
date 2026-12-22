module

public import ANNS.ChapterIII.NadelSingularWeights

/-! # ANNS III.2.134. Nadel coherence for singular Hermitian line bundles and compatibility with III.2.133 -/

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


open Atlas ComplexTangent HodgeVolume ChartModel
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {a c : Chart X}
    (ha : A.Admits a) {x : X} {φ ψ : X → EReal} {f : X → ℂ}

open HolBundle HolBundle.Presentation Bundle
open scoped ContDiff
variable {V : X → Type} [∀ y,AddCommGroup (V y)] [∀ y,Module ℂ (V y)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    (s : P.SingularMetric)

variable {s}

def ofWeights (h : PshWeights s) : DefiningIdeal A.object := intrinsic h.models

/-- III.2.134, second alternative. This ideal has the local integrability
criterion of the line weights in any frame. -/
theorem theorem_2_134_metric (h : PshWeights s) : (ofWeights h).IsCoherent :=
  intrinsic_coherent _

theorem ofWeights_germ (h : PshWeights s) (a : P.Display) (hx : x ∈ a.base)
    {U : Opens X} (hy : x ∈ U) (t : A.Ring U) :
    A.object.space.presheaf.germ U x hy t ∈ (ofWeights h).atPoint x ↔
      LocalMass A (frameWeight s a) (Atlas.extend t) x :=
  (intrinsic_at_germ h.models hy t).trans (mass_in_frame s a hx).symm

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {k : ℕ} {b : A.Pure k} (g : Fundamental.Metric b)

theorem ofWeights_eq_multiplier (h : PshWeights s) :
    ofWeights h = s.multiplier g :=
  intrinsic_eq_ideal h.models g (s.admissible g)

theorem theorem_2_134_singular (h : PshWeights s) :
    (s.multiplier g).IsCoherent := by
  rw [← ofWeights_eq_multiplier g h]
  exact theorem_2_134_metric h

theorem coherent_of_semipositive (hp : s.Semipositive) :
    (s.multiplier g).IsCoherent :=
  theorem_2_134_singular g (positive_weights s hp)

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
