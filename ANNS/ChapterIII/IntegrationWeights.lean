module

public import ANNS.ChapterIII.IntegrationDensity
public import ANNS.ChapterIII.NonnegativePartition

/-! # ANNS III.2.96. Every finite smooth partition computes the same absolutely convergent integral -/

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

abbrev Weights (L : Compacts s.domain.space) :=
  letI := charted b
  CompactSmoothPartition (E := Model p) (fun y ↦ (coord b y).source) (L : Set s.domain.space)

theorem positive_weights (L : Compacts s.domain.space) :
    letI := charted b
    ∃ P : s.Weights b L, ∀ i x, 0 ≤ P.weight i x := by
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := Atlas.Paired.smooth b ∞
  exact partition_nonnegative L.isCompact (fun i ↦ (coord b i).open_source)
    (fun x _ ↦ mem_iUnion.mpr ((oriented b).covers x))

variable (f : Form h a C (p * 2)) (L : Compacts s.domain.space) (P : s.Weights b L)

theorem weighted_integrable :
    letI := charted b
    ∀ i : P.Index,
    IntegrableOn (fun z ↦ P.weight i ((coord b (P.chart i)).symm z) •
      s.density h a b C f (P.chart i) z) (coord b (P.chart i)).target volume := by
  let := charted b
  intro i
  exact chart_weight_integrable volume _ _ (s.density_integrable h a b C f _) _
    (P.weight i).property.continuous (P.compact i) (P.subordinate i)

include P in
theorem value_sum (hf : Supported (coord b) L (s.density h a b C f)) :
    letI := charted b
    s.value h a b C f L = ∑ i : P.Index,chartIntegral (coord b (P.chart i)) volume
       (s.density h a b C f (P.chart i)) (P.weight i) := by
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := Atlas.Paired.smooth b ∞
  exact integral_eq_partition (coord b) volume (oriented b) L _
    (s.density_integrable h a b C f) hf (s.density_compatible h a b C f)
    P (Subset.refl _)

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
