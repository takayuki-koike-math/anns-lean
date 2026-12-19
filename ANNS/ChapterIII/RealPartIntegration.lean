module

public import ANNS.ChapterIII.StrongScalarTests

/-! # ANNS III.2.103. Positivity of the real part on complex tangent planes suffices for real estimates -/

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

theorem re_nonnegative (f : Test h a C K (p * 2)) (hf : ∀ x,∀ L : H p →L[ℂ] H n,
    0 ≤ (atPoint h a C f.val x (fun i ↦ L (Frame.paired p i))).re) :
    0 ≤ (s.current h a b C K f).re := by
  let := charted b
  obtain ⟨P,hP⟩ := s.positive_weights b (s.pulledCarrier h a C K f)
  rw [s.current_sum h a b C K f P,Complex.re_sum]
  refine Finset.sum_nonneg (fun i _ ↦ ?_)
  unfold chartIntegral
  refine le_of_le_of_eq ?_ (integral_re (s.weighted_integrable h a b C f.val _ P i))
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (coord b (P.chart i)).open_target.measurableSet] with z hz
  obtain ⟨L,he⟩ := s.density_frame h a b C f.val (P.chart i) z hz
  rw [he]
  change 0 ≤ Complex.re (_ • _)
  rw [Complex.smul_re,smul_eq_mul]
  exact mul_nonneg (hP i _) (hf _ L)

theorem rotate_norm (z : ℂ) : ∃ c : ℂ,‖c‖ ≤ 1 ∧ (c * z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨0,by simp,by simp [hz]⟩
  refine ⟨(‖z‖ : ℂ) / z,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]
  rw [div_mul_cancel₀ _ hz,Complex.ofReal_re]

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
