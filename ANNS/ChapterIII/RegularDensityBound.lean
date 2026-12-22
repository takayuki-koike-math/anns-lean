module

public import ANNS.ChapterIII.RegularPullback
public import ANNS.ChapterIII.RegularVariation
public import ANNS.ChapterIII.TestPointwiseLinear
public import ANNS.ChapterIII.GramUniformBound

/-! # ANNS III.2.96. Uniform density estimate on the inverse image of a compact chart set. -/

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
variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k p q : ℕ}
    {A B : Set R.space} {D : Opens (H n)}
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral
open ManifoldSimplexCurrents ManifoldExteriorDerivative
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Centers Form Test basis localForm)
variable (s : Param R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)
    (C : Centers h a) (K : CompactExhaustion R.space)
open Bidegree Bidegree.Frame Metric
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (field carrier)
variable {ι : Type} (t : ι → s.domain.space) {u : ι → s.domain.space → ℝ}

namespace Param

theorem density_zero (g : Form h a C (p * 2)) (y : s.domain.space) (z : Model p)
    (hz : field h a C g (s.project ((coord b y).symm z)) = 0) :
    s.density h a b C g y z = 0 := by
  unfold density coefficient ManifoldPullback.form
  unfold field at hz
  rw [hz]
  rfl

theorem field_zero (f : Test h a C K k) {x : R.space} (hx : x ∉ carrier h a C K f) :
    field h a C f.val x = 0 := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  have hz := (C.formCover (Fin k)).sectionCarrier_supported f x hx
  change (C.formCover (Fin k)).glue f.val x = 0 at hz
  unfold field scalarForm
  rw [hz, map_zero]

abbrev charts (i : ι) := coord b (t i)
abbrev densities (g : Form h a C (p * 2)) (i : ι) := s.density h a b C g (t i)

variable (q : R.space)

abbrev window := s.project ⁻¹' (a.coord q).source
abbrev inChart := a.coord q ∘ s.project

def coordinates (i : ι) : View (s.charts b t i) (s.window h a q) (s.inChart h a q) where
  openSet := (a.coord q).open_source.preimage s.continuous
  representative := s.viewC h a b (t i) q
  agree _ := rfl
  analytic _ hz hx := s.view_analytic h a b (t i) q hz hx

theorem injective_chart : InjOn (s.inChart h a q) (s.window h a q) :=
  fun _ hx _ hy he => s.inj ((a.coord q).injOn hx hy he)

theorem eval (g : Form h a C (p*2)) (i : ι) {z : Model p}
    (hz : z ∈ (s.charts b t i).target)
    (hx : (s.charts b t i).symm z ∈ s.window h a q) :
    s.densities h a b C t g i z =
      localForm h a C g q (s.inChart h a q ((s.charts b t i).symm z))
        (fun j => (s.coordinates h a b t q i).sheet.frame z (paired p j)) :=
  s.density_complex h a b C (t i) q g hz hx

theorem density_bound (g : Form h a C (p*2)) {L : Set (H n)}
    (hl : IsCompact L) (ht : L ⊆ (a.coord q).target) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i z, z ∈ (s.charts b t i).target →
      (s.charts b t i).symm z ∈ s.window h a q →
      s.inChart h a q ((s.charts b t i).symm z) ∈ L →
      ‖s.densities h a b C t g i z‖ ≤ M * J ((s.coordinates h a b t q i).sheet.frame z) := by
  obtain ⟨M,hm,hb⟩ := gram_compact hl
    ((Source.local_smooth h a C g q).continuousOn.mono ht)
  refine ⟨M,hm,fun i z hz hx hy => ?_⟩
  rw [s.eval h a b C t q g i hz hx]
  exact hb _ hy _

end Param

end ANNS.ChapterIII.RegularIntegration

