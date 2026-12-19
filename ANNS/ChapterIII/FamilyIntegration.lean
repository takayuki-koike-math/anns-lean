module

public import ANNS.ChapterIII.IntegrableAlong
public import ANNS.ChapterIII.PieceFormula
public import ANNS.ChapterIII.AnalyticIntegral

/-! # ANNS III.2.100. Unweighted identity, Stokes and admissibility for the actual finite integration family -/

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

variable (W : Window h a q Ω U)
    (P : s.Weights b (s.overWindow h a q W))
    (hP : letI := charted b; ∀ i x, 0 ≤ P.weight i x)
    {u : H n → WithBot ℝ}

theorem family_integral {η : Field (Bidegree.Test Ω) n} {f : Test h a C K (p*2)}
    (he : Extension h a C K q η f) :
    let Q := s.family h a b q W P hP
    Q.functional Ω Q.one η = s.current h a b C K f := by
  let := charted b
  intro Q
  rw [s.extension_sum h a b C K q W he P,Family.functional_apply]
  symm
  exact Finset.sum_congr rfl fun i _ ↦
    s.piece_formula h a b C K q W (P.chart i) (P.weight i) (P.subordinate i)
      (P.weight i).property.continuous (hP i) he

include C K in
theorem family_stokes (hp : 0 < p) :
    let Q := s.family h a b q W P hP
    Frame.Stokes (Q.functional Ω Q.one) := by
  intro Q η
  obtain ⟨f,he,hz⟩ := s.stokes h a b C K q hp (W.inner.trans W.chart) η
  exact (s.family_integral h a b C K q W P hP he).trans hz

theorem family_admissible (hu : s.IntegrableAlong h a b q U u) :
    (s.family h a b q W P hP).Admissible u := by
  let := charted b
  intro i
  exact s.regular_admissible h a b q hu W (P.chart i) (P.weight i) (P.subordinate i)
    (P.weight i).property.continuous (hP i)

theorem computes_extension {T₀ : StrongDual ℂ (Test h a C K (p*2))}
    (ht : IsIntegral h a C K A p T₀)
    {η : Field (Bidegree.Test Ω) n} {f : Test h a C K (p*2)}
    (he : Extension h a C K q η f) :
    let Q := s.family h a b q W P hP
    Q.functional Ω Q.one η = T₀ f := by
  rw [ht.eq_current s b]
  exact s.family_integral h a b C K q W P hP he

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
