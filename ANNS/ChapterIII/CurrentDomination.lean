module

public import ANNS.ChapterIII.GlobalTestMajorant
public import ANNS.ChapterIII.IntegratedMajorant

/-! # ANNS III.2.103. One positive majorant works simultaneously for all integration currents -/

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

open Bidegree
open scoped ComplexOrder


open ChartScalarReconstruction
open scoped Manifold

theorem uniform_majorant (f : Test h a C K (p*2)) :
    ∃ g : Test h a C K (p*2),Strong h a C p g.val ∧
      ∀ (A : Set R.space) (T : StrongDual ℂ (Test h a C K (p*2))),
        IsIntegral h a C K A p T → ‖T f‖ ≤ (T g).re := by
  obtain ⟨g,hg,he⟩ := global_majorant h a C K f
  refine ⟨g,hg,?_⟩
  intro A T ht
  obtain ⟨s,b,_⟩ := ht.formula
  rw [ht.eq_current s b]
  exact s.current_majorant h a b C K f g he

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
