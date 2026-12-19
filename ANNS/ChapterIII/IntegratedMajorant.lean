module

public import ANNS.ChapterIII.RealPartIntegration

/-! # ANNS III.2.103. Absolute mass estimate from the real part of a rotated test -/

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

theorem current_majorant (f g : Test h a C K (p*2)) (he : ∀ x,Controls h a C K p f g x) :
    ‖s.current h a b C K f‖ ≤ (s.current h a b C K g).re := by
  obtain ⟨c,hc,hz⟩ := rotate_norm (s.current h a b C K f)
  suffices hs : 0 ≤ (s.current h a b C K (g - c • f)).re by
    rw [map_sub,map_smul,Complex.sub_re,smul_eq_mul,hz] at hs
    exact sub_nonneg.mp hs
  apply s.re_nonnegative h a b C K
  intro x L
  have ht : atPoint h a C (g - c • f).val x =
      atPoint h a C g.val x - c • atPoint h a C f.val x := by
    change pointLM h a C K _ x (g - c • f) = _
    rw [map_sub,map_smul]; rfl
  rw [ht,ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.smul_apply,
    Complex.sub_re,smul_eq_mul]
  apply sub_nonneg.mpr
  refine (Complex.re_le_norm _).trans (?_ : ‖c * _‖ ≤ _)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (he x L)

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
