module

public import ANNS.ChapterIII.CurrentCoordinates

/-! # ANNS III.2.96. Equation (172) with absolute convergence on the regular loci characterizes the functional -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

variable (T₀ : StrongDual ℂ (Test h a C K (p * 2)))

/-- Equation (172), using only chart domains in the regular locus.
The empty cycle has the empty integral. -/
def Computes : Prop :=
  (IsEmpty (regularPart R A) → T₀ = 0) ∧
  ∀ [Nonempty (regularPart R A)] (f : Test h a C K (p * 2))
      (P : s.Weights b (s.pulledCarrier h a C K f)),
    letI := charted b
    T₀ f = finiteIntegral volume (fun i ↦ s.param b (P.chart i))
      (fun i ↦ s.density h a b C f.val (P.chart i)) (fun i ↦ P.weight i ∘ s.lift) ∧
    ∀ i : P.Index, IntegrableOn (fun z ↦ P.weight i (s.lift ((s.param b (P.chart i)).symm z)) •
      s.density h a b C f.val (P.chart i) z) (s.param b (P.chart i)).target volume

theorem computes_iff : s.Computes h a b C K T₀ ↔ T₀ = s.current h a b C K := by
  constructor
  · intro hu
    cases isEmpty_or_nonempty (regularPart R A) with
    | inl he => exact (hu.1 he).trans (s.empty_current h a b C K).symm
    | inr he =>
      let := charted b
      apply ContinuousLinearMap.ext
      intro f
      obtain ⟨P,_⟩ := s.positive_weights b (s.pulledCarrier h a C K f)
      exact (hu.2 f P).1.trans (s.formula_172 h a b C K f P).symm
  · rintro rfl
    exact ⟨fun _ ↦ s.empty_current h a b C K,fun f P ↦
      ⟨s.formula_172 h a b C K f P,s.absolute h a b C f.val _ P⟩⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
