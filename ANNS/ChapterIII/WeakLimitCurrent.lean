module

public import ANNS.ChapterIII.SupportedBanachSteinhaus

/-! # ANNS III.2.103. Banach–Steinhaus on the fixed-support stages of the test space -/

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

open Bidegree
open scoped ComplexOrder


open ChartScalarReconstruction
open scoped Manifold

variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]

theorem weak_limit_continuous (G : ι → StrongDual ℂ (Test h a C K k))
    (g : Test h a C K k →ₗ[ℂ] ℂ)
    (hg : ∀ f,Tendsto (fun i ↦ G i f) l (𝓝 (g f))) : Continuous g := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let V := C.formCover (Fin k)
  apply (V.testSpace_continuous_iff K g).mpr
  intro j
  let F := fun i ↦ (G i).comp (V.stageInclusion K j)
  let u := fun f : V.supported (K j) ↦ g (V.stageInclusion K j f)
  exact WeakLimit.stage V (K j) F u (fun f ↦ hg (V.stageInclusion K j f))

theorem weak_limit (G : ι → StrongDual ℂ (Test h a C K k))
    (g : Test h a C K k → ℂ)
    (hg : ∀ f,Tendsto (fun i ↦ G i f) l (𝓝 (g f))) :
    ∃ T : StrongDual ℂ (Test h a C K k),∀ f,T f = g f := by
  let L : Test h a C K k →ₗ[ℂ] ℂ := {
    toFun := g
    map_add' := fun f u ↦ tendsto_nhds_unique (hg (f+u))
      (by simpa only [map_add] using (hg f).add (hg u))
    map_smul' := fun c f ↦ tendsto_nhds_unique (hg (c • f))
      (by simpa only [map_smul,smul_eq_mul,RingHom.id_apply] using (hg f).const_mul c) }
  exact ⟨⟨L,weak_limit_continuous h a C K G L hg⟩,fun _ ↦ rfl⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
