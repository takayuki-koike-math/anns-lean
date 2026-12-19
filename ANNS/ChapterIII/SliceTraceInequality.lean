module

public import ANNS.ChapterIII.RealSliceTest
public import ANNS.ChapterIII.RemainderLaplacian

/-! # ANNS III.2.103. Removal along a regular line in the limiting Lelong normalization -/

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

def Enough (β : H n ≃L[ℂ] ℂ × H p) (Ω : Opens (H n))
    (f : H n → ℂ) (v : H n → WithBot ℝ) (c : ℝ) (y : Model p) : Prop :=
  ∀ t : ℂ,slice β y t ∈ Ω → f (slice β y t) = 0 →
    analyticOrderAt (f ∘ slice β y) t = 1 ∧ c < number v (slice β y t)

theorem slice_excess (hv : PotentialCurrent.Potential Ω v) (hc : 0 ≤ c)
    (he : Enough β Ω f₀ v c y) :
    Excess (lineDomain β y Ω) (f₀ ∘ slice β y) (v ∘ slice β y) c := by
  intro t ht hz
  obtain ⟨ho,hl⟩ := he t ht hz
  have hh := hv.valid (show slice β y t ∈ Ω from ht)
  have hd : dir β ≠ 0 := by
    intro h
    have he := congrArg β h
    simp [dir] at he
  let _ : Nontrivial (H n) := ⟨_,_,hd⟩
  exact ⟨ho,_,hl,hh.attained.precomp (g := fun z ↦ (β z).1) (hc.trans hl.le)
    (slice_analytic β y t).differentiableAt (Eventually.of_forall (slice_fst β y))⟩

theorem slice_trace (hv : PotentialCurrent.Potential Ω v) (hf : AnalyticOnNhd ℂ f₀ Ω)
    (hc : 0 ≤ c) (he : Enough β Ω f₀ v c y)
    (hF : ∀ᵐ t ∂(volume : Measure ℂ),slice β y t ∈ Ω →
      f₀ (slice β y t) ≠ 0 ∧ v (slice β y t) ≠ ⊥)
    (φ : RTest Ω) (hφ : ∀ z,0 ≤ φ z) :
    0 ≤ ∫ t,(realValue v (slice β y t) - c * realLog f₀ (slice β y t)) *
      traceDir (dir β) φ (slice β y t) := by
  have hd : dir β ≠ 0 := by
    intro h
    have he := congrArg β h
    simp [dir] at he
  have hs : OneVariable.SubharmonicOn (v ∘ slice β y) (lineDomain β y Ω) := by
    change OneVariable.SubharmonicOn (v ∘ slice β y) (slice β y ⁻¹' (Ω : Set (H n)))
    rw [slice_line]
    exact hv.psh.slice _ _ hd
  have hm := remainder_laplacian (V := lineDomain β y Ω)
    (fun t ht ↦ (hf _ ht).comp (slice_analytic β y t)) hs hc (slice_excess β y hv hc he)
    ((ae_restrict_iff' (lineDomain β y Ω).isOpen.measurableSet).mpr hF)
    (realSlice β y φ) (fun _ ↦ hφ _)
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 4 by norm_num)
  rw [← integral_const_mul]
  refine hm.trans_eq (integral_congr_ae (Eventually.of_forall fun t ↦ ?_))
  dsimp only
  rw [lap_realSlice]
  change (realValue v (slice β y t) - c * realLog f₀ (slice β y t)) * (4 * _) = _
  ring

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
