module

public import ANNS.ChapterIII.InducedSeries
public import ANNS.ChapterIII.SeriesL1

/-! # ANNS III.2.100. Integral convergence on compact ambient windows with all regular sheets included. -/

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

variable {s h a b q} {u : H n → WithBot ℝ} {G : ℕ → H n → ℝ}

variable (ha : AnalyticSubset R A) (hp : ∀ z,localDim (subspace R A) z = p)
include C K ha hp in
theorem InducedL1.convergence (hm : s.InducedL1 h a b q U u) :
    ∃ P : Division (coord b),∀ {Ω V : Opens (H n)},V ≤ U → ∀ W : Window h a q Ω V,
      (∀ i,(s.part h a b q W P i).Admissible u) ∧
      Summable (fun i => (s.part h a b q W P i).volumeTerm (realValue u)) ∧
      ∀ G : ℕ → H n → ℝ, Descent V u G →
        Tendsto (fun j => ∑' i,(s.part h a b q W P i).volumeTerm (G j - realValue u))
          atTop (𝓝 0) := by
  obtain ⟨P,hP⟩ := hm
  refine ⟨P,fun {Ω V} hi W => ?_⟩
  obtain ⟨hf,hs⟩ := hP hi W
  refine ⟨hf,hs,fun G hd => ?_⟩
  let Q : Series p n := s.series h a b C K q W P ha hp
  exact Q.L1_convergence hd (s.series_inside h a b C K q W P ha hp) ⟨hf,hs⟩

end Param

end ANNS.ChapterIII.RegularIntegration
