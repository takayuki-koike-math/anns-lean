module

public import ANNS.ChapterIII.SliceAlmostEverywhere
public import ANNS.ChapterI.SubharmonicCriterion

/-! # ANNS III.2.103. Real scalar tests on affine fibres, with the trace and volume factors -/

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

def lineDomain (Ω : Opens (H n)) : Opens ℂ :=
  ⟨slice β y ⁻¹' Ω,Ω.isOpen.preimage (continuous_iff_continuousAt.mpr
    (fun t ↦ (slice_analytic β y t).continuousAt))⟩

def realSlice (φ : RTest Ω) : OneVariable.RealTest (lineDomain β y Ω) := by
  have hs : tsupport (φ ∘ slice β y) ⊆ slice β y ⁻¹' tsupport φ :=
    closure_minimal (fun _ hz ↦ subset_tsupport φ hz) ((isClosed_tsupport φ).preimage
      (continuous_iff_continuousAt.mpr fun t ↦ (slice_analytic β y t).continuousAt))
  refine ⟨φ ∘ slice β y,φ.contDiff.comp (contDiff_iff_contDiffAt.mpr fun t ↦
    ((slice_analytic β y t).restrictScalars (𝕜 := ℝ)).contDiffAt),?_,
    fun _ hz ↦ φ.tsupport_subset (hs hz)⟩
  have he : Continuous (fun z : H n ↦ (β z).1) := β.continuous.fst
  apply (φ.hasCompactSupport.isCompact.image he).of_isClosed_subset (isClosed_tsupport _)
  exact fun t ht ↦ ⟨slice β y t,hs ht,slice_fst β y t⟩

theorem lap_realSlice (φ : RTest Ω) (t : ℂ) :
    Δ (⇑(realSlice β y φ)) t = 4 * traceDir (dir β) φ (slice β y t) := by
  change Δ (⇑φ ∘ slice β y) t = _
  rw [slice_line,lap_line (φ.contDiff.contDiffAt.of_le (by simp)),traceDir]
  ring

theorem fubini_real (hr : Integrable r volume) :
    (∫ y, ∫ t,r (slice β y t)) = (factor β : ℝ) * ∫ z,r z := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,← integral_complex_ofReal,← integral_complex_ofReal]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun _ ↦
    (integral_complex_ofReal (f := fun t ↦ r (slice β _ t))).symm)) ?_
  exact fubini β hr.ofReal

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
