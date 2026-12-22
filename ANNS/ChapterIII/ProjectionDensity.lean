module

public import ANNS.ChapterIII.DivisorIntegralLocal
public import ANNS.ChapterIII.HorizontalVolume

/-! # ANNS III.2.99. The density of a horizontal projection test on the source of integration -/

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

open Slicing Bidegree

/-- The test form is ψ times the pullback of the real volume of the base
in the indicated chart, extended by zero. -/
structure Horizontal (q : R.space) (L : H n →L[ℂ] H p) (ψ : H n → ℂ)
    (f : Test h a C K (p*2)) : Prop where
  off : ∀ x,x ∉ (a.coord q).source → field h a C f.val x = 0
  on_chart : ∀ z ∈ (a.coord q).target,localForm h a C f.val q z = ψ z • horizontal L
  captures : ∀ x ∈ (a.coord q).source,ψ (a.coord q x) ≠ 0 → x ∈ carrier h a C K f

variable (q : R.space) (L : H n →L[ℂ] H p) (ψ : H n → ℂ) (y : s.domain.space)

def projection : Model p → Model p := base L ∘ s.view h a b y q

def patch : Set (Model p) :=
  {z | z ∈ (coord b y).target ∧ s.project ((coord b y).symm z) ∈ (a.coord q).source}

theorem patch_open : IsOpen (s.patch h a b q y) :=
  (coord b y).continuousOn_symm.isOpen_inter_preimage (coord b y).open_target
    ((a.coord q).open_source.preimage s.proper.continuous)

theorem projection_smooth {z : Model p} (hz : z ∈ s.patch h a b q y) :
    ContDiffAt ℝ 1 (s.projection h a b q L y) z :=
  (base L).contDiff.contDiffAt.comp _
    ((((s.view_analytic h a b y q hz.1 hz.2).contDiffAt (n := 1)).restrict_scalars ℝ).comp _
      (Atlas.Paired.join p).contDiff.contDiffAt)

theorem projection_det {z : Model p} (hz : z ∈ s.patch h a b q y) :
    (fderiv ℝ (s.projection h a b q L y) z).det =
    Complex.normSq (LinearMap.det (L.comp
      (fderiv ℂ (s.viewC h a b y q) (Atlas.Paired.join p z))).toLinearMap) :=
  base_jac L (s.view_analytic h a b y q hz.1 hz.2).differentiableAt

theorem horizontal_density {f : Test h a C K (p*2)} (hf : Horizontal h a C K q L ψ f)
    {z : Model p} (hz : z ∈ s.patch h a b q y) :
    s.density h a b C f.val y z = |(fderiv ℝ (s.projection h a b q L y) z).det| •
      ψ (s.view h a b y q z) := by
  rw [s.density_complex h a b C y q f.val hz.1 hz.2,
    hf.on_chart (s.view h a b y q z) ((a.coord q).map_source hz.2),ContinuousAlternatingMap.smul_apply]
  change ψ (s.view h a b y q z) * horizontal L (fun i ↦ fderiv ℂ (s.viewC h a b y q) (Atlas.Paired.join p z)
    (Frame.paired p i)) = _
  rw [horizontal_eval,s.projection_det h a b q L y hz,abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.real_smul,mul_comm]

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
