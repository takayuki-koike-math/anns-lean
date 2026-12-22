module

public import ANNS.ChapterIII.RestrictionOnSheet

/-! # ANNS III.2.100. The usual restriction formula holds on a neighborhood of every regular point -/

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

variable {S : Field (Current Ω) n}

theorem SingleChart.mono (hh : s.SingleChart h a b q y U) (hi : Ω ≤ U) :
    s.SingleChart h a b q y Ω :=
  ⟨Set.Subset.trans hi hh.target,fun z hz ht ↦ hh.covered z hz (hi ht)⟩

theorem regular_2_100 (ht : IsIntegral h a C K A p T₀)
    (hs : IsWedge h a C K q T₀ U Ω u S)
    (hu : Potential Ω u) (hm : s.IntegrableAlong h a b q Ω u)
    (hx : x ∈ regularPart R A) (hq : x ∈ (a.coord q).source) (hz : a.coord q x ∈ Ω) :
    ∃ (y : s.domain.space) (V D : Opens (H n)) (hh : s.SingleChart h a b q y V)
      (hi : D ≤ Ω) (W : Window h a q D V),a.coord q x ∈ D ∧ V ≤ Ω ∧
      ∃! T : Field (Current (s.parameterDomain h a b q y V)) p,
        PotentialCurrent.Pull (s.viewC h a b y q) (PotentialCurrent.current V u) T ∧
        ∀ η,action D (PotentialCurrent.restrict hi S) η =
          (2:ℂ)^p * action (s.parameterDomain h a b q y V) T
            (hh.proper.pullTest (Restriction.push (W.inner.trans W.outer) η)) := by
  obtain ⟨y,L,hl,hh⟩ := s.single_chart_at h a b q hx hq
  let V := L ⊓ Ω
  have hv : a.coord q x ∈ V := ⟨hl,hz⟩
  have hh' := hh.mono (show V ≤ L from inf_le_left)
  have hj : V ≤ Ω := inf_le_right
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (V.isOpen.mem_nhds hv)
  let D : Opens (H n) := ⟨Metric.ball (a.coord q x) r,Metric.isOpen_ball⟩
  let W : Window h a q D V :=
    ⟨_,isCompact_closedBall _ _,Metric.ball_subset_closedBall,he,he.trans hh'.target⟩
  have hi : D ≤ Ω := (W.inner.trans W.outer).trans hj
  exact ⟨y,V,D,hh',hi,W,Metric.mem_ball_self hr,hj,
    (hs.mono hi).usual ht hh' W (hu.mono hj) (hm.mono hj)⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
