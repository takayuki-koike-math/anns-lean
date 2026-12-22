module

public import ANNS.ChapterIII.PositiveChartFields

/-! # ANNS III.2.103. Transport a nonnegative member of a manifold partition to a real scalar test -/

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

namespace Siu

open Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Weil (Component)
open ManifoldExteriorDerivative Atlas.Potential
open Integration.DivisorCurrent (Family Terms)
open scoped Manifold

open Plurisubharmonic.Representation Integration.Lelong
open Bidegree (StrongAt)
open Bidegree.Frame


variable {h a C K} {q : R.space} {f g : FormTest h a C K}
    {u v : H n → FormValue n} {T₀ : Current h a C K} {Ω : Opens (H n)}

open IsManifold

theorem weight_in_chart (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (q : R.space) {w : R.space → ℝ} (hw : letI := a.charted
      ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ,ℝ) ∞ w)
    (hk : HasCompactSupport w) (hs : tsupport w ⊆ (a.coord q).source ∩ U)
    (hp : ∀ x,0 ≤ w x) :
    ∃ φ : RTest (region ⟨n,a.coord q⟩ U), (∀ z,0 ≤ φ z) ∧
      ∀ y ∈ (a.coord q).source,φ (a.coord q y) = w y := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let c := a.coord q
  let ψ : H n → ℝ := c.target.indicator (w ∘ c.symm)
  have hct : tsupport w ⊆ c.source := fun _ hx ↦ (hs hx).1
  have hK := hk.isCompact.image_of_continuousOn (c.continuousOn.mono hct)
  have hu : tsupport ψ ⊆ c '' tsupport w := by
    refine closure_minimal ?_ hK.isClosed
    intro z hz
    have hm : z ∈ c.target := by
      by_contra e
      exact hz (indicator_of_notMem e _)
    refine ⟨c.symm z,subset_tsupport _ ?_,c.right_inv hm⟩
    exact fun h' ↦ hz ((indicator_of_mem hm _).trans h')
  have ht : tsupport ψ ⊆ region ⟨n,a.coord q⟩ U := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := hu hz
    exact Atlas.mem_coords (hs hx).1 (hs hx).2
  have hd : ContDiff ℝ ∞ ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ c.target
    · have hh := (contMDiffOn_symm_of_mem_maximalAtlas (a.orientedCover.smooth q)).contMDiffAt
        (c.open_target.mem_nhds hz)
      refine (contMDiffAt_iff_contDiffAt.mp (hw.contMDiffAt.comp z hh)).congr_of_eventuallyEq ?_
      exact (c.open_target.eventually_mem hz).mono fun _ hy ↦ indicator_of_mem hy _
    have he : z ∉ tsupport ψ := fun h' ↦ hz (ht h').1
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp he)
  refine ⟨⟨ψ,hd,hK.of_isClosed_subset (isClosed_tsupport _) hu,ht⟩,
    fun z ↦ indicator_nonneg (fun _ _ ↦ hp _) z,?_⟩
  intro y hy
  change ψ (c y) = _
  rw [show ψ (c y) = w (c.symm (c y)) from indicator_of_mem (c.map_source hy) _,c.left_inv hy]

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
