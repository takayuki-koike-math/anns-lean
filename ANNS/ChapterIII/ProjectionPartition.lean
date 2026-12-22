module

public import ANNS.ChapterIII.ProjectionSheets

/-! # ANNS III.2.99. The weighted sum on the entire smooth source -/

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

variable (q : R.space) (L : H n →L[ℂ] H p) (ψ : H n → ℂ)
    (y : s.domain.space) (w : s.domain.space → ℝ)

def overBase := base L ∘ a.coord q ∘ s.project

theorem contribution {f : Test h a C K (p*2)} (hf : Horizontal h a C K q L ψ f)
    (hw : Continuous w) (hc : HasCompactSupport w) (hs : tsupport w ⊆ (coord b y).source) :
    SumIntegral volume (row (s.strip h a q) (s.overBase h a q L) (s.load h a q ψ w))
      (chartIntegral (coord b y) volume (s.density h a b C f.val y) w) := by
  apply reindex (s.sheet_integral h a b C K q L ψ y w hf hw hc hs) (coord b y).symm
  · exact (coord b y).symm.injOn.mono (fun _ hz ↦ hz.1)
  · exact fun _ hz ↦ hz.2
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ rfl
  intro z hz hn
  have hm : z ∈ (coord b y).source := hs (subset_tsupport w (show w z ≠ 0 from
    fun he ↦ hn (by simp [load,he])))
  exact ⟨coord b y z,⟨(coord b y).map_source hm,by rwa [(coord b y).left_inv hm]⟩,
    (coord b y).left_inv hm⟩

theorem slices {f : Test h a C K (p*2)} (hf : Horizontal h a C K q L ψ f) :
    SumIntegral volume (row (s.strip h a q) (s.overBase h a q L)
      (ψ ∘ a.coord q ∘ s.project)) (s.current h a b C K f) := by
  let := charted b
  obtain ⟨P,_⟩ := s.positive_weights b (s.pulledCarrier h a C K f)
  rw [s.current_sum h a b C K f P]
  apply row_sum (v := fun i ↦ s.load h a q ψ (P.weight i))
  · exact fun i _ ↦ s.contribution h a b C K q L ψ (P.chart i) (P.weight i) hf
      (P.weight i).property.continuous (P.compact i) (P.subordinate i)
  intro x hx
  simp only [load,Function.comp_apply,← Finset.sum_smul]
  by_cases he : ψ (a.coord q (s.project x)) = 0
  · simp [he]
  have hL : x ∈ s.pulledCarrier h a C K f := hf.captures _ hx.2 he
  rw [P.sum_eq_one x hL,one_smul]

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
