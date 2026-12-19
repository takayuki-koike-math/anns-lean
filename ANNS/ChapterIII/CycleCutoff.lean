module

public import ANNS.ChapterIII.IntegrationSupport
public import ANNS.ChapterI.ManifoldCompactCutoff
public import ANNS.ChapterI.BundleCurrentMultiplication

/-! # ANNS III.2.97. Existence of a compact smooth cutoff near the trace of the support -/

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

def supp (g : Form h a C k) : Set R.space :=
  letI := h.hausdorff
  letI := a.charted
  letI := a.real ∞
  (C.formCover (Fin k)).closedSupport g

theorem field_off (g : Form h a C k) {x : R.space} (hx : x ∉ supp h a C g) :
    field h a C g x = 0 := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  have he : (C.formCover (Fin k)).glue g x = 0 := by
    by_contra hn
    exact hx (subset_closure hn)
  unfold field scalarForm
  rw [he,map_zero]

structure Cutoff (D : Set R.space) where
  weight : R.space → ℂ
  smooth : letI := a.charted
           ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ,ℂ) ∞ weight
  compact : HasCompactSupport weight
  one_near : ∀ x ∈ D, weight =ᶠ[𝓝 x] 1

theorem exists_cutoff {D : Set R.space} (hd : IsCompact D) : Nonempty (Cutoff h a D) := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let := h.countable
  let := ChartedSpace.locallyCompactSpace (H n) R.space
  obtain ⟨L,hl,hi,_⟩ := exists_compact_between hd isOpen_univ (subset_univ D)
  let χ := ManifoldOpenPartitions.compactCutoff (E := H n)
    (⟨interior L,isOpen_interior⟩ : Opens R.space) ⟨D,hd⟩ hi
  refine ⟨χ.weight,χ.smooth,hl.of_isClosed_subset (isClosed_tsupport _) ?_,χ.one_near⟩
  intro x hx
  by_contra hn
  have ht : x ∉ interior L := fun hh ↦ hn (interior_subset hh)
  obtain ⟨y,hy,he⟩ := ((mem_closure_iff_frequently.mp
    (show x ∈ closure (Function.support χ.weight) from hx)).and_eventually
      (χ.zero_away x ht)).exists
  exact hy he

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
