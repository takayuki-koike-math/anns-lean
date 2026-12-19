module

public import ANNS.ChapterIII.LocalSliceMultiplicity

/-! # ANNS III.2.103. One-variable logarithmic formula on the open slice of the equation -/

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


variable (β : H n ≃L[ℂ] ℂ × H (n-1))
    {y : Model (n-1)} {t : ℂ} {T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}

open scoped Laplacian

theorem Cuts.line_log (hu : Cuts h P U u) (hy : Clean h a q (proj β) P y)
    (φ : Bidegree.Test (region ⟨n,a.coord q⟩ U)) :
    (∫ t, realLog (u ∘ (a.coord q).symm) (slice β y t) •
        contractTest (dir β) φ (slice β y t)) =
      (Real.pi:ℂ) * OneVariable.sumDirac ((u ∘ (a.coord q).symm) ∘ slice β y)
        (φ ∘ slice β y) := by
  have hs (z) (hz : z ∈ tsupport (φ ∘ slice β y)) :
      slice β y z ∈ region ⟨n,a.coord q⟩ U := φ.tsupport_subset (tsupport_slice β y φ hz)
  have hc : ContDiff ℝ ∞ (φ ∘ slice β y) :=
    φ.contDiff.comp (contDiff_iff_contDiffAt.mpr fun z ↦
      ((slice_analytic β y z).restrictScalars (𝕜 := ℝ)).contDiffAt)
  have he := Slicing.line_log hc (compact_slice β y φ)
    (f := (u ∘ (a.coord q).symm) ∘ slice β y)
    (fun z hz ↦ (hu.analytic a q _ (hs z hz)).comp (slice_analytic β y z))
    (fun z hz ↦ (hu.on_line β hy ((a.coord q).map_target (hs z hz).1) (hs z hz).2
      ((a.coord q).right_inv (hs z hz).1) φ).1)
  apply mul_left_cancel₀ (show (4:ℂ) ≠ 0 by norm_num)
  rw [← mul_assoc,← he,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by
    dsimp only
    rw [lap_slice β φ y t,realLog,Complex.real_smul,Complex.real_smul]
    simp only [Function.comp_apply]
    ring)

theorem real_log_eq (u : H n → ℂ) :
    realLog u = realValue (Poles.single ∘ u) := by
  funext z
  by_cases h : u z = 0 <;> simp [realLog,realValue,Poles.single,h]

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
