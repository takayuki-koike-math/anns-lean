module

public import ANNS.ChapterIII.IntegrationDensity

/-! # ANNS III.2.96. The density is calculated by the derivative of the actual parametrization into an ambient chart -/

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

def localForm (g : Form h a C k) (q : R.space) :
    H n → H n [⋀^Fin k]→L[ℝ] ℂ :=
  letI := h.hausdorff
  letI := a.charted
  letI := a.real ∞
  coordinate (a.coord q) (scalarForm C g)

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

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
