module

public import ANNS.ChapterIII.RegularParameter
public import ANNS.ChapterIII.ComplexDensity

/-! # ANNS III.2.96. Pullback to the regular part using the Chapter I coefficient and chart formulas. -/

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

namespace Param

theorem sigma (l : s.smooth.chart.atlas.Pure p) : SigmaCompactSpace s.domain.space := by
  let := s.smooth.hausdorff
  let := s.smooth.countable
  let := charted l
  let := ChartedSpace.locallyCompactSpace (Model p) s.domain.space
  infer_instance

theorem project_smooth :
    letI := charted b
    letI := a.charted
    ContMDiff 𝓘(ℝ,Model p) 𝓘(ℝ,H n) ∞ s.project := map_smooth b a (s.regular_map h) ∞

def density (f : Form h a C (p * 2)) (y : s.domain.space) : Model p → ℂ :=
  letI := h.hausdorff
  letI := a.charted
  letI := a.real ∞
  letI := s.smooth.hausdorff
  letI := s.sigma b
  letI := charted b
  letI := Atlas.Paired.smooth b ∞
  coefficient C s.project (basis p) (coord b y) f

theorem density_integrable (f : Form h a C (p * 2)) (y : s.domain.space) :
    LocallyIntegrableOn (s.density h a b C f y) (coord b y).target volume := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := Atlas.Paired.smooth b ∞
  exact coefficient_locallyIntegrable C s.project (s.project_smooth h a b) (basis p) volume
    (coord b y) ((oriented b).smooth y) f

theorem density_compatible (f : Form h a C (p * 2)) :
    Compatible (coord b) (s.density h a b C f) := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := Atlas.Paired.smooth b ∞
  exact coefficients_compatible C s.project (basis p) (coord b) (oriented b) f

def view (y : s.domain.space) (q : R.space) : Model p → H n :=
  a.coord q ∘ s.project ∘ (coord b y).symm

variable (y : s.domain.space) (q : R.space) {z : Model p}

theorem map_mdifferentiable (hz : z ∈ (coord b y).target) :
    letI := a.charted
    MDifferentiableAt 𝓘(ℝ,Model p) 𝓘(ℝ,H n) (s.project ∘ (coord b y).symm) z := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := Atlas.Paired.smooth b ∞
  exact ((s.project_smooth h a b).mdifferentiable (by simp) _).comp z
    ((ChartTangentMaps.chart_mdifferentiable _ ((oriented b).smooth y)).mdifferentiableAt_symm hz)

theorem density_chart (g : Form h a C (p * 2)) (hz : z ∈ (coord b y).target)
    (hq : s.project ((coord b y).symm z) ∈ (a.coord q).source) :
    s.density h a b C g y z = localForm h a C g q (s.view h a b y q z)
      (fun i ↦ fderiv ℝ (s.view h a b y q) z (basis p i)) := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := Atlas.Paired.smooth b ∞
  unfold density
  rw [coefficient_eq_parameter C _ (s.project_smooth h a b) _ _ ((oriented b).smooth _) _ hz]
  exact congrArg (fun t ↦ t (⇑(basis p))) (pullback_chart (a.coord q)
    (a.orientedCover.smooth q) (s.project ∘ (coord b y).symm) (scalarForm C g)
    hq (s.map_mdifferentiable h a b y hz))

open Atlas

def viewC (y : s.domain.space) (q : R.space) : H p → H n :=
  a.coord q ∘ s.project ∘ (b.coord y).symm

theorem view_eq : s.view h a b y q = s.viewC h a b y q ∘ Paired.join p := rfl

theorem view_analytic (hz : z ∈ (coord b y).target)
    (hq : s.project ((coord b y).symm z) ∈ (a.coord q).source) :
    AnalyticAt ℂ (s.viewC h a b y q) (Paired.join p z) :=
  coord_analytic (b.admitted y) (a.admitted q) (s.regular_map h) _ hz.2 hq

theorem view_diff (hz : z ∈ (coord b y).target)
    (hq : s.project ((coord b y).symm z) ∈ (a.coord q).source) :
    DifferentiableAt ℝ (s.view h a b y q) z :=
  ((s.view_analytic h a b y q hz hq).differentiableAt.restrictScalars ℝ).comp z
    (Paired.join p).differentiableAt

theorem density_complex (g : Form h a C (p * 2)) (hz : z ∈ (coord b y).target)
    (hq : s.project ((coord b y).symm z) ∈ (a.coord q).source) :
    s.density h a b C g y z = localForm h a C g q (s.view h a b y q z)
      (fun i ↦ fderiv ℂ (s.viewC h a b y q) (Paired.join p z) (Paired.join p (basis p i))) := by
  rw [s.density_chart h a b C y q g hz hq, s.view_eq h a b y q]
  have he := (s.view_analytic h a b y q hz hq).differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [(he.comp z (Paired.join p).hasFDerivAt).fderiv]
  rfl

end Param

end ANNS.ChapterIII.RegularIntegration

