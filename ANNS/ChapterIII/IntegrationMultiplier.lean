module

public import ANNS.ChapterIII.CurrentCoordinates

/-! # ANNS III.2.96. Multiplication by a scalar commutes with the pullback density and keeps the original support bound -/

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

def SmoothScalar (φ : R.space → ℂ) : Prop :=
  letI := a.charted
  ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ,ℂ) ∞ φ

def mulTest {φ : R.space → ℂ} (hφ : SmoothScalar h a φ) (f : Test h a C K k) :
    Test h a C K k :=
  letI := h.hausdorff
  letI := a.charted
  letI := a.real ∞
  (C.formCover (Fin k)).testMultiply φ hφ K f

variable {φ : R.space → ℂ} (hφ : SmoothScalar h a φ) (f : Test h a C K (p * 2))

theorem density_mul (y : s.domain.space) (z : Model p) :
    s.density h a b C (mulTest h a C K hφ f).val y z =
      φ (s.project ((coord b y).symm z)) * s.density h a b C f.val y z := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := Atlas.Paired.smooth b ∞
  unfold density coefficient ManifoldPullback.form scalarForm mulTest
  rw [SmoothBundle.CoordinateCover.testMultiply_glue,map_smul]
  rfl

theorem current_mul_sum (P : s.Weights b (s.pulledCarrier h a C K f)) :
    letI := charted b
    s.current h a b C K (mulTest h a C K hφ f) =
      ∑ i : P.Index,chartIntegral (coord b (P.chart i)) volume
        (s.density h a b C (mulTest h a C K hφ f).val (P.chart i)) (P.weight i) := by
  let := charted b
  have hs : Supported (coord b) (s.pulledCarrier h a C K f)
      (s.density h a b C (mulTest h a C K hφ f).val) := by
    intro y z hz ho
    rw [s.density_mul h a b C K hφ f,s.density_supported h a b C K f y z hz ho,mul_zero]
  rw [s.current_eq h a b C K,s.value_independent h a b C _ _ _
    (s.density_supported h a b C K _) hs]
  exact s.value_sum h a b C _ _ P hs

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
