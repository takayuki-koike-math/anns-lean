module

public import ANNS.ChapterIII.CycleTransport

/-! # ANNS III.2.100. The plane along the desingularization transforms by the complex differential -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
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

open Bidegree
open scoped TensorProduct

variable {Ω : Opens (H n)} {r : ℕ}

open Restriction
variable (q : R.space) {U : Opens (H n)}

open Plurisubharmonic Plurisubharmonic.PotentialCurrent
variable (T₀ : StrongDual ℂ (Test h a C K (p*2))) {u v : H n → WithBot ℝ}
    {G : ℕ → H n → ℝ} {S S' : Bidegree.Field (Current Ω) n}

open ANNS.ChapterIII.Jacobian
variable {h a C K q T₀} {q' : R.space} {D V : Opens (H n)} {Q Q' : Family p n}
    {T : Field (Current D) n}

variable {s b} {y : s.domain.space} {z : Model p}

theorem Overlap.patch (H : Overlap h a q q' U V)
    (hz : z ∈ s.patch h a b q y) (hu : s.view h a b y q z ∈ U) :
    z ∈ s.patch h a b q' y := by
  have hx : (a.coord q).symm ((a.coord q) (s.project ((coord b y).symm z))) ∈
      (a.coord q').source := (H.domain hu).2
  rw [(a.coord q).left_inv hz.2] at hx
  exact ⟨hz.1,hx⟩

theorem view_change (q' : R.space) (hz : z ∈ s.patch h a b q y) :
    toChart h a q q' (s.view h a b y q z) = s.view h a b y q' z := by
  simp only [view,toChart,Function.comp_apply,(a.coord q).left_inv hz.2]

theorem Overlap.plane_change (H : Overlap h a q q' U V)
    (hz : z ∈ s.patch h a b q y) (hu : s.view h a b y q z ∈ U) :
    s.plane h a b q' y z =
      (fderiv ℂ (toChart h a q q') (s.view h a b y q z)).comp (s.plane h a b q y z) := by
  let w := Atlas.Paired.join p z
  have hx : w ∈ (b.coord y).target := hz.1.2
  have hc : ContinuousAt (s.project ∘ (b.coord y).symm) w :=
    s.proper.continuous.continuousAt.comp ((b.coord y).continuousAt_symm hx)
  have he : s.viewC h a b y q' =ᶠ[𝓝 w] (toChart h a q q') ∘ s.viewC h a b y q := by
    filter_upwards [hc ((a.coord q).open_source.mem_nhds hz.2)] with t ht
    exact congrArg (a.coord q') ((a.coord q).left_inv ht).symm
  exact he.fderiv_eq.trans (fderiv_comp w
    (show DifferentiableAt ℂ (toChart h a q q') (s.viewC h a b y q w) from
      (H.transition.forward _ hu).differentiableAt)
    (s.view_analytic h a b y q hz.1 hz.2).differentiableAt)

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
