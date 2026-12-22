module

public import ANNS.ChapterIII.SeriesUnweighted
public import ANNS.ChapterIII.RegularIntegralFormula

/-! # ANNS III.2.100. Local integrability on the regular locus, including compact sets meeting the singularities. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open ANNS.ChapterIII ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules
open ComplexGeometry.AnalyticGeometry
open LocalCoordinates
open ComplexGeometry.AnalyticGeometry.Integration
open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat
variable {R T : LocRingSpC} {x : R.space}  {n m k p : ℕ}
    {A B : Set R.space}
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral
open ManifoldSimplexCurrents ManifoldExteriorDerivative
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Centers Form Test basis localForm)
variable (s : Param R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open ComplexGeometry.AnalyticGeometry.Integration.Source
open ComplexGeometry.AnalyticGeometry.Integration.Restriction
open scoped TensorProduct
variable {Ω U V D : Opens (H n)} (q : R.space)
    (W : Window h a q Ω U) (y : s.domain.space) (w : s.domain.space → ℝ)

namespace Param


open Plurisubharmonic

/-- The index type and the compactly supported partition are on the regular
locus alone. No proper parametrization is required. -/
def InducedL1 (U : Opens (H n)) (u : H n → WithBot ℝ) : Prop :=
  ∃ P : Division (coord b),∀ {Ω V : Opens (H n)},V ≤ U → ∀ W : Window h a q Ω V,
    (∀ i,(s.part h a b q W P i).Admissible u) ∧
    Summable fun i => (s.part h a b q W P i).volumeTerm (realValue u)

variable {s h a b q} {u : H n → WithBot ℝ}

theorem InducedL1.mono (hu : s.InducedL1 h a b q U u) (hi : V ≤ U) :
    s.InducedL1 h a b q V u := by
  obtain ⟨P,hP⟩ := hu
  exact ⟨P,fun hi' => hP (hi'.trans hi)⟩

/-- Expanded version. The last sum is the integral of the absolute value with
the induced volume on the inverse image of a compact subset of the ambient chart. -/
theorem inducedL1_iff :
    s.InducedL1 h a b q U u ↔
      ∃ P : Division (coord b),∀ {Ω V : Opens (H n)},V ≤ U → ∀ W : Window h a q Ω V,
        let Q := s.part h a b q W P
        (∀ i,(∀ᵐ z ∂volume.restrict (Q i).box,
          Frame.J ((Q i).L z) ≠ 0 → u ((Q i).F z) ≠ ⊥) ∧
          IntegrableOn (fun z => realValue u ((Q i).F z) * Frame.J ((Q i).L z)) (Q i).box volume) ∧
        Summable fun i => ∫ z in (Q i).box, |(Q i).w z| * |realValue u ((Q i).F z)| *
          Frame.J ((Q i).L z) := by
  constructor
  · rintro ⟨P,hP⟩
    refine ⟨P,fun {Ω V} hi W => ?_⟩
    obtain ⟨hf,hs⟩ := hP hi W
    exact ⟨fun i => ⟨(hf i).finite,(hf i).integrable⟩,hs⟩
  · rintro ⟨P,hP⟩
    refine ⟨P,fun {Ω V} hi W => ?_⟩
    obtain ⟨hf,hs⟩ := hP hi W
    exact ⟨fun i => ⟨(hf i).1,(hf i).2⟩,hs⟩

end Param

end ANNS.ChapterIII.RegularIntegration
