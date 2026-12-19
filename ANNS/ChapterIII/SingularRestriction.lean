module

public import ANNS.ChapterIII.RegularMassConvergence

/-! # ANNS III.2.100. Remark III.2.100 on an arbitrary pure-dimensional singular analytic set in a manifold -/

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

variable {T₀}

theorem restriction_in_window (ht : IsIntegral h a C K A p T₀) (hp : 0 < p)
    (W : Window h a q Ω U) (hu : s.IntegrableAlong h a b q U u) (hd : Descent U u G) :
    (∃! T, IsWeighted h a C K q T₀ U Ω u T) ∧
    (∃! S, IsWedge h a C K q T₀ U Ω u S) ∧
    ∀ S, IsWedge h a C K q T₀ U Ω u S → ClosedRestriction p S := by
  obtain ⟨Q,hQ,h₀⟩ := s.realize h a b C K q ht W hu
  have hw : IsWeighted h a C K q T₀ U Ω u (Q.weighted Ω (Q.mass h₀)) := ⟨Q,hQ,h₀,rfl⟩
  have hs : IsWedge h a C K q T₀ U Ω u (Q.wedge Ω h₀) := ⟨_,hw,rfl⟩
  exact ⟨⟨_,hw,fun _ he ↦ he.unique hw hd⟩,⟨_,hs,fun _ he ↦ he.unique hs hd⟩,
    fun _ he ↦ he.positive ht hp hd⟩

theorem singular_2_100 (ht : IsIntegral h a C K A p T₀) (hp : 0 < p)
    (hu : s.IntegrableAlong h a b q U u) (hs : Psh U u)
    {z : H n} (hz : z ∈ U) (hc : z ∈ (a.coord q).target) :
    ∃ V Ω : Opens (H n),z ∈ Ω ∧ Ω ≤ V ∧ V ≤ U ∧ (V : Set (H n)) ⊆ (a.coord q).target ∧
      (∃ G,Descent V u G) ∧ (∃! T, IsWeighted h a C K q T₀ V Ω u T) ∧
      (∃! S, IsWedge h a C K q T₀ V Ω u S) ∧
      ∀ S, IsWedge h a C K q T₀ V Ω u S → ClosedRestriction p S := by
  let D := (U : Set (H n)) ∩ (a.coord q).target
  let U' : Opens (H n) := ⟨D,U.isOpen.inter (a.coord q).open_target⟩
  obtain ⟨V,hz',hi,G,hd⟩ := local_descent (U := U') (hs.mono inter_subset_left) ⟨hz,hc⟩
  have hV : V ≤ U := fun _ h ↦ (hi h).1
  have hV' : (V : Set (H n)) ⊆ (a.coord q).target := fun _ h ↦ (hi h).2
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (V.isOpen.mem_nhds hz')
  let B : Opens (H n) := ⟨Metric.ball z δ,Metric.isOpen_ball⟩
  let W : Window h a q B V := ⟨_,isCompact_closedBall z δ,Metric.ball_subset_closedBall,
    hb,hb.trans hV'⟩
  exact ⟨V,B,Metric.mem_ball_self hδ,W.inner.trans W.outer,hV,hV',⟨G,hd⟩,
    s.restriction_in_window h a b C K q ht hp W (hu.mono hV) hd⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
