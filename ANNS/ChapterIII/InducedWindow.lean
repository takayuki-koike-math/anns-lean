module

public import ANNS.ChapterIII.CycleChartStokes
public import ANNS.ChapterIII.ProjectionSheets
public import ANNS.ChapterIII.RestrictionIndependent

/-! # ANNS III.2.100. Localizing an integration source over one compact subset of a potential chart -/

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

structure Window (Ω U : Opens (H n)) where
  base : Set (H n)
  compact : IsCompact base
  inner : (Ω : Set (H n)) ⊆ base
  outer : base ⊆ U
  chart : base ⊆ (a.coord q).target

variable (W : Window h a q Ω U)

def overWindow : Compacts s.domain.space :=
  preimageCarrier s.project s.proper ⟨(a.coord q).symm '' W.base,
    W.compact.image_of_continuousOn ((a.coord q).continuousOn_symm.mono W.chart)⟩

theorem over_source {t : s.domain.space} (ht : t ∈ s.overWindow h a q W) :
    s.project t ∈ (a.coord q).source ∧ a.coord q (s.project t) ∈ U := by
  change s.project t ∈ (a.coord q).symm '' W.base at ht
  obtain ⟨z,hz,he⟩ := ht
  rw [← he,(a.coord q).right_inv (W.chart hz)]
  exact ⟨(a.coord q).map_target (W.chart hz),W.outer hz⟩

theorem extension_supported {η : Field (Bidegree.Test Ω) n}
    {f : Test h a C K (p*2)} (he : Extension h a C K q η f) :
    Supported (coord b) (s.overWindow h a q W) (s.density h a b C f.val) := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  intro y z _ ht
  apply s.density_zero h a b C
  change scalarForm C f.val = ChartTest.extend (a.coord q) (Frame.form (p*2) η) at he
  unfold field
  rw [he]
  exact ChartTest.supported _ _ (fun hm ↦ ht
    (Set.image_mono ((Frame.support_form η).2.trans W.inner) hm))

theorem extension_sum {η : Field (Bidegree.Test Ω) n} {f : Test h a C K (p*2)}
    (he : Extension h a C K q η f) (P : s.Weights b (s.overWindow h a q W)) :
    letI := charted b
    s.current h a b C K f = ∑ i : P.Index,chartIntegral (coord b (P.chart i)) volume
      (s.density h a b C f.val (P.chart i)) (P.weight i) := by
  have ht := s.extension_supported h a b C K q W he
  rw [s.current_eq h a b C K f,
    s.value_independent h a b C _ _ _ (s.density_supported h a b C K f) ht]
  exact s.value_sum h a b C _ _ P ht

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
