module

public import ANNS.ChapterIII.SeriesTrace
public import ANNS.ChapterIII.SeriesCurrent
public import ANNS.ChapterIII.RegularIntegralCurrent

/-! # ANNS III.2.100. Summability of the induced volume and the chart formula without a proper model. -/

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


variable (P : Division (coord b))
    (ha : AnalyticSubset R A) (hp : ∀ z,localDim (subspace R A) z = p)

open Plurisubharmonic.Representation

include C K ha hp in
theorem finite_volume :
    Summable (fun i => (s.part h a b q W P i).volumeTerm (fun _ => 1)) := by
  let D : Opens (H n) := ⟨(a.coord q).target,(a.coord q).open_target⟩
  obtain ⟨ψ,_,hψ⟩ := bump (Ω := D) W.compact W.chart
  let φ := complexify D ψ
  have ho : ∀ z ∈ W.base,φ z = 1 := by
    intro z hz
    rw [show φ z = (ψ z : ℂ) from rfl,hψ z hz,Complex.ofReal_one]
  obtain ⟨f,he⟩ := extension (r := p*2) h a C K q (Ω := D) (fun _ hx => hx)
    (φ ⊗ₜ[ℂ] Frame.traceForm p n)
  exact Summable.of_nonneg_of_le (fun _ => Piece.volumeTerm_nonneg _ _)
    (s.trace_le h a b C K q W P ho he) (s.computes h a b C K P ha hp f).1

def series : Series p n :=
  ⟨P.Index,s.part h a b q W P,s.finite_volume h a b C K q W P ha hp⟩

theorem series_inside : (s.series h a b C K q W P ha hp).Inside U :=
  ⟨W.base,W.compact,W.outer,s.part_maps h a b q W P⟩

theorem series_integral
    {η : Field (Bidegree.Test Ω) n} {f : Test h a C K (p*2)}
    (he : Extension h a C K q η f) :
    let Q := s.series h a b C K q W P ha hp
    Q.functional Ω Q.one η = s.current h a b C K ha hp f := by
  intro Q
  have hs := (s.computes h a b C K P ha hp f).2
  rw [Series.functional_apply,← hs.tsum_eq]
  apply tsum_congr
  intro i
  exact (s.piece_formula h a b C K q W (P.point i) (P.weight i)
    (P.weights.inside i) (P.weights.continuous i) (P.weights.nonneg i)
    (P.weights.compact i) he).symm

end Param

end ANNS.ChapterIII.RegularIntegration
