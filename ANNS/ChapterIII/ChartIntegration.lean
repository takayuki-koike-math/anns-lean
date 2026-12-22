module

public import ANNS.ChapterIII.RegularClosedStokes
public import ANNS.ChapterIII.FamilyIntegration

/-! # ANNS III.2.100. Realizations of the integration current on an ambient chart and exact comparison across sources -/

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

variable (T₀ : StrongDual ℂ (Test h a C K (p*2)))

structure Realizes (U Ω : Opens (H n)) (Q : Family p n) : Prop where
  sub : Ω ≤ U
  chart : (Ω : Set (H n)) ⊆ (a.coord q).target
  inside : Q.Inside U
  value : ∀ (η : Field (Bidegree.Test Ω) n) (f : Test h a C K (p*2)),
    Extension h a C K q η f → Q.functional Ω Q.one η = T₀ f

variable {h a C K q T₀} {Q Q' : Family p n} {u : H n → WithBot ℝ}

theorem Realizes.functional {V : Opens (H n)}
    (hQ : Realizes h a C K q T₀ U Ω Q) (hQ' : Realizes h a C K q T₀ V Ω Q') :
    Q.functional Ω Q.one = Q'.functional Ω Q'.one := by
  apply LinearMap.ext
  intro η
  obtain ⟨f,hf⟩ := extension (r := p*2) h a C K q hQ.chart η
  exact (hQ.value _ _ hf).trans (hQ'.value _ _ hf).symm

theorem Realizes.stokes (hQ : Realizes h a C K q T₀ U Ω Q)
    (ht : IsIntegral h a C K A p T₀) (hp : 0 < p) : Frame.Stokes (Q.functional Ω Q.one) := by
  intro η
  obtain ⟨f,hf,hz⟩ := RegularIntegration.closed_chart_stokes h a C K q ht.closed hp hQ.chart η
  rw [hQ.value _ f hf,hz]

variable (h a C K q)

theorem realize (ht : IsIntegral h a C K A p T₀) (W : Window h a q Ω U)
    (hu : s.IntegrableAlong h a b q U u) :
    ∃ Q : Family p n,Realizes h a C K q T₀ U Ω Q ∧ Q.Admissible u := by
  let := charted b
  obtain ⟨P,hP⟩ := s.positive_weights b (s.overWindow h a q W)
  refine ⟨s.family h a b q W P hP,⟨W.inner.trans W.outer,W.inner.trans W.chart,
    s.family_inside h a b q W P hP,fun _ _ he ↦ ?_⟩,
    s.family_admissible h a b q W P hP hu⟩
  exact s.computes_extension h a b C K q W P hP ht he

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
