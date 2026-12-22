module

public import ANNS.ChapterIII.DensityInChart

/-! # ANNS III.2.96. The tangent frame on which a test form is evaluated consists of complex pairs -/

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

open Atlas

def viewC (y : s.domain.space) (q : R.space) : H p → H n :=
  a.coord q ∘ s.project ∘ (b.coord y).symm

variable (y : s.domain.space) (q : R.space) {z : Model p}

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

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
