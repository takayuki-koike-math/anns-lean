module

public import ANNS.ChapterIII.InducedSeries
public import ANNS.ChapterIII.SeriesGluing

/-! # ANNS III.2.100. Weighted currents on a pure analytic subset without resolution. -/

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

namespace Direct

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)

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

open ANNS.ChapterIII.Jacobian
variable {h a C K q T₀} {q' : R.space} {D V : Opens (H n)} {Q Q' : Series p n}
    {T : Field (Current D) n}


/-- Local integrability against induced volume on the canonical regular part.
All charts in this definition belong to the regular part or the ambient space. -/
def IntegrableAlong (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (A : Set R.space) (p : ℕ) (q : R.space) (U : Opens (H n)) (u : H n → WithBot ℝ) : Prop :=
  ∃ (ha : AnalyticSubset R A) (hd : ∀ z,localDim (subspace R A) z = p),
    (RegularIntegration.regularParam (example_2_31_i h) ha).InducedL1 h a
      (RegularIntegration.regular_pure (example_2_31_i h) ha hd) q U u

theorem IntegrableAlong.mono (hu : IntegrableAlong h a A p q U u) (hi : V ≤ U) :
    IntegrableAlong h a A p q V u := by
  obtain ⟨ha,hd,hg⟩ := hu
  exact ⟨ha,hd,hg.mono hi⟩

theorem realize (ht : IsIntegral h a C K A p T₀) (W : Window h a q Ω U)
    (hu : IntegrableAlong h a A p q U u) :
    ∃ Q : Series p n,Realizes h a C K q T₀ U Ω Q ∧ Q.Admissible u := by
  obtain ⟨ha,hd,P,hP⟩ := hu
  let s := RegularIntegration.regularParam (example_2_31_i h) ha
  let b := RegularIntegration.regular_pure (example_2_31_i h) ha hd
  obtain ⟨hm,hv⟩ := hP le_rfl W
  refine ⟨s.series h a b C K q W P ha hd,⟨W.inner.trans W.outer,W.inner.trans W.chart,
    s.series_inside h a b C K q W P ha hd,fun η f he => ?_⟩,hm,hv⟩
  rw [ht.toRegular.eq_integral ha hd]
  exact s.series_integral h a b C K q W P ha hd he

theorem restriction_in_window (ht : IsIntegral h a C K A p T₀) (hp : 0 < p)
    (W : Window h a q Ω U) (hu : IntegrableAlong h a A p q U u) (hd : Descent U u G) :
    (∃! T, IsWeighted h a C K q T₀ U Ω u T) ∧
    (∃! S, IsWedge h a C K q T₀ U Ω u S) ∧
    ∀ S, IsWedge h a C K q T₀ U Ω u S → ClosedRestriction p S := by
  obtain ⟨Q,hQ,h₀⟩ := realize ht W hu
  have hw : IsWeighted h a C K q T₀ U Ω u (Q.weighted Ω (Q.mass h₀)) := ⟨Q,hQ,h₀,rfl⟩
  have hs : IsWedge h a C K q T₀ U Ω u (Q.wedge Ω h₀) := ⟨_,hw,rfl⟩
  exact ⟨⟨_,hw,fun _ he ↦ he.unique hw hd⟩,⟨_,hs,fun _ he ↦ he.unique hs hd⟩,
    fun _ he ↦ he.positive ht hp hd⟩

theorem singular_2_100 (ht : IsIntegral h a C K A p T₀) (hp : 0 < p)
    (hu : IntegrableAlong h a A p q U u) (hs : Psh U u)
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
    restriction_in_window ht hp W (hu.mono hV) hd⟩

end Direct

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
