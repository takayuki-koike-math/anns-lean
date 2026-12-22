module

public import ANNS.ChapterIII.SliceTraceInequality

/-! # ANNS III.2.103. The local distributional inequality from almost all ordinary slices -/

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

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal ManifoldExteriorDerivative Plurisubharmonic Plurisubharmonic.Representation

open Plurisubharmonic.LelongNumber
variable {h a C K} {f : Sections R.space ⊤} {q : R.space}

open Atlas.Potential
variable {P : Component R} {u : R.space → ℂ} {Ω : Opens (H n)}


open InnerProductSpace
open scoped Laplacian
variable (β : H n ≃L[ℂ] ℂ × H p) (y : Model p)
    {v : H n → WithBot ℝ} {r : H n → ℝ} {f₀ : H n → ℂ} {c : ℝ}

theorem removed_trace (hv : PotentialCurrent.Potential Ω v) (hf : AnalyticOnNhd ℂ f₀ Ω)
    (hl : PotentialCurrent.Potential Ω (Poles.single ∘ f₀))
    (hc : 0 ≤ c) (he : ∀ᵐ y ∂volume,Enough β Ω f₀ v c y)
    (φ : RTest Ω) (hφ : ∀ z,0 ≤ φ z) :
    c * (∫ z,realLog f₀ z * traceDir (dir β) φ z) ≤
      ∫ z,realValue v z * traceDir (dir β) φ z := by
  have h₁ := trace_integrable hv.integrable (dir β) φ
  have h₂ : Integrable (fun z ↦ realLog f₀ z * traceDir (dir β) φ z) volume := by
    rw [real_log_eq]
    exact trace_integrable hl.integrable _ _
  rw [← sub_nonneg,← integral_const_mul,← integral_sub h₁ (h₂.const_mul c)]
  apply nonneg_of_mul_nonneg_right _ (show 0 < (factor β : ℝ) from factor_pos β)
  rw [← fubini_real β (r := fun z ↦ realValue v z * traceDir (dir β) φ z -
    c * (realLog f₀ z * traceDir (dir β) φ z)) (h₁.sub (h₂.const_mul c))]
  apply integral_nonneg_of_ae
  filter_upwards [he,line_finite β hv,line_finite β hl] with y hy hv' hl'
  have hF : ∀ᵐ t ∂(volume : Measure ℂ),slice β y t ∈ Ω →
      f₀ (slice β y t) ≠ 0 ∧ v (slice β y t) ≠ ⊥ := by
    filter_upwards [hv',hl'] with t ht ht' hm
    refine ⟨?_,ht hm⟩
    intro hz
    exact ht' hm (by simp [hz,Poles.single])
  refine (slice_trace β y hv hf hc hy hF φ hφ).trans_eq ?_
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp only [sub_mul,mul_assoc])

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
