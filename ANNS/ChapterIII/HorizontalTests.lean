module

public import ANNS.ChapterIII.ChartTestExists
public import ANNS.ChapterIII.DivisorSlices

/-! # ANNS III.2.99. Construction and uniqueness of the horizontal tests for a surjective base projection -/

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

theorem horizontal_ne (L : H n →L[ℂ] H p) (hs : ∃ M : H p →L[ℂ] H n,L.comp M = .id ℂ _) :
    horizontal L ≠ 0 := by
  obtain ⟨M,hM⟩ := hs
  intro he
  have h' := horizontal_eval L M
  rw [he,hM] at h'
  change (0:ℂ) = (Complex.normSq (LinearMap.det (LinearMap.id : H p →ₗ[ℂ] H p)) : ℂ) at h'
  simp at h'

theorem horizontal_exists (q : R.space) (L : H n →L[ℂ] H p)
    (hs : ∃ M : H p →L[ℂ] H n,L.comp M = .id ℂ _)
    (ψ : H n → ℂ) (hψ : ContDiff ℝ ∞ ψ) (ht : tsupport ψ ⊆ (a.coord q).target)
    (hk : HasCompactSupport ψ) :
    ∃ f : Test h a C K (p*2), Horizontal h a C K q L ψ f := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞

  let c := a.coord q
  have hc := a.orientedCover.smooth q
  let η (z : H n) := ψ z • horizontal L
  have he : ContDiff ℝ ∞ η := hψ.smul contDiff_const
  have hm : tsupport η ⊆ tsupport ψ := by
    apply closure_mono
    intro z hz h
    apply hz
    unfold η
    rw [show ψ z = 0 from h]
    exact zero_smul ℂ (horizontal L)
  obtain ⟨f,hf⟩ := ChartTest.exists_test c hc η C K he.contDiffOn (hm.trans ht)
    (hk.of_isClosed_subset (isClosed_tsupport _) hm)
  have hi (z : H n) (hz : z ∈ c.target) :
      localForm h a C f.val q z = ψ z • horizontal L := by
    change coordinate c (scalarForm C f.val) z = _
    rw [hf]
    exact ChartTest.extend_coord c hc η hz
  refine ⟨f,fun x hx ↦ (congrFun hf x).trans (ChartTest.extend_off c η hx),hi,?_⟩
  intro x hx hn
  by_contra he'
  have hz : field h a C f.val x = 0 := field_off h a C f.val he'
  have heq : localForm h a C f.val q (c x) = 0 := by
    change (field h a C f.val (c.symm (c x))).compContinuousLinearMap
      (ChartTangentMaps.inverseTangent c (c x)) = _
    rw [c.left_inv hx,hz]
    rfl
  exact smul_ne_zero hn (horizontal_ne L hs) ((hi _ (c.map_source hx)).symm.trans heq)

variable {h a C K}

theorem Horizontal.unique {q : R.space} {L : H n →L[ℂ] H p} {ψ : H n → ℂ}
    {f g : Test h a C K (p*2)}
    (hf : Horizontal h a C K q L ψ f) (hg : Horizontal h a C K q L ψ g) : f = g := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞

  apply Subtype.ext
  apply scalarForm_injective C
  funext x
  by_cases hx : x ∈ (a.coord q).source
  · have he := (hf.on_chart _ ((a.coord q).map_source hx)).trans
      (hg.on_chart _ ((a.coord q).map_source hx)).symm
    let c := a.coord q
    have hc := a.orientedCover.smooth q
    rw [← ChartScalarReconstruction.section_coordinate c hc (scalarForm C f.val) hx,
        ← ChartScalarReconstruction.section_coordinate c hc (scalarForm C g.val) hx]
    exact congrArg (fun v : Frame.Alt n (p*2) ↦ v.compContinuousLinearMap
      (mfderiv 𝓘(ℝ,H n) 𝓘(ℝ,H n) c x)) he
  exact (hf.off _ hx).trans (hg.off _ hx).symm

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
