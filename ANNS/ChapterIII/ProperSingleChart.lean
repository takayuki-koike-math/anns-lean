module

public import ANNS.ChapterIII.RegularSingleChart

/-! # ANNS III.2.100. Properness of the parameter map and the exact compact domain to integrate over -/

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
variable (y : s.domain.space) {u : H n → WithBot ℝ}

variable {s h a b C K q y} {T₀ : StrongDual ℂ (Test h a C K (p*2))}

theorem SingleChart.upstairs (hh : s.SingleChart h a b q y U)
    (W : Window h a q Ω U) :
    (s.overWindow h a q W : Set s.domain.space) ⊆ (b.coord y).source :=
  fun _ hz ↦ hh.covered _ (s.over_source h a q W hz).1 (s.over_source h a q W hz).2

theorem SingleChart.parameter_compact_set (hh : s.SingleChart h a b q y U)
    (W : Window h a q Ω U) :
    (s.parameterDomain h a b q y U : Set (H p)) ∩ s.viewC h a b y q ⁻¹' W.base =
      b.coord y '' (s.overWindow h a q W : Set s.domain.space) := by
  ext z
  constructor
  · rintro ⟨hz,hw⟩
    have ht : (b.coord y).symm z ∈ s.overWindow h a q W :=
      ⟨_,hw,(a.coord q).left_inv hz.2.1⟩
    exact ⟨_,ht,(b.coord y).right_inv hz.1⟩
  rintro ⟨t,ht,rfl⟩
  have hi := hh.upstairs W ht
  obtain ⟨hs,hu⟩ := s.over_source h a q W ht
  have hb : a.coord q (s.project t) ∈ W.base := by
    change s.project t ∈ (a.coord q).symm '' W.base at ht
    obtain ⟨z,hz,he⟩ := ht
    rwa [← he,(a.coord q).right_inv (W.chart hz)]
  change (b.coord y t ∈ (b.coord y).target ∧ s.project ((b.coord y).symm (b.coord y t)) ∈
    (a.coord q).source ∩ a.coord q ⁻¹' (U : Set (H n))) ∧
    a.coord q (s.project ((b.coord y).symm (b.coord y t))) ∈ W.base
  rw [(b.coord y).left_inv hi]
  exact ⟨⟨(b.coord y).map_source hi,hs,hu⟩,hb⟩

theorem SingleChart.proper (hh : s.SingleChart h a b q y U) :
    ProperParam (s.viewC h a b y q) (s.parameterDomain h a b q y U) U := by
  refine ⟨s.parameter_sub h a b q y,fun B hc hi ↦ ?_⟩
  let W : Window h a q ⊥ U := ⟨B,hc,empty_subset _,hi,hi.trans hh.target⟩
  rw [hh.parameter_compact_set W]
  exact (s.overWindow h a q W).isCompact.image_of_continuousOn
    ((b.coord y).continuousOn.mono (hh.upstairs W))

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
