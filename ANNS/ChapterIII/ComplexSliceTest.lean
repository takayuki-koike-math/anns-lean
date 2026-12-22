module

public import ANNS.ChapterIII.LineFiberCount
public import ANNS.ChapterIII.LinePotential
public import ANNS.ChapterIII.LeviTestTrace

/-! # ANNS III.2.99. Test functions on affine lines and the factor four for a complex-valued test -/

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

variable (β : H n ≃L[ℂ] ℂ × H p)

open Plurisubharmonic Plurisubharmonic.Representation Jet Levi InnerProductSpace
open scoped Laplacian
variable {Ω : Opens (H n)}

theorem slice_line (y : Model p) :
    slice β y = line (slice β y 0) (dir β) := by
  funext t
  rw [Plurisubharmonic.line,add_comm,← slice_add,add_zero]

theorem slice_analytic (y : Model p) (t : ℂ) : AnalyticAt ℂ (slice β y) t := by
  rw [slice_line]
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)

theorem tsupport_slice (y : Model p) (φ : H n → ℂ) :
    tsupport (φ ∘ slice β y) ⊆ slice β y ⁻¹' tsupport φ := by
  have h : Continuous (slice β y) := continuous_iff_continuousAt.mpr fun t ↦
    (slice_analytic β y t).continuousAt
  exact closure_minimal (fun _ hz ↦ subset_tsupport φ hz) ((isClosed_tsupport φ).preimage h)

theorem compact_slice (y : Model p) (φ : Bidegree.Test Ω) :
    HasCompactSupport (φ ∘ slice β y) := by
  have he : Continuous (fun z : H n ↦ (β z).1) := β.continuous.fst
  apply (φ.hasCompactSupport.isCompact.image he).of_isClosed_subset (isClosed_tsupport _)
  exact fun t ht ↦ ⟨slice β y t,tsupport_slice β y φ ht,slice_fst β y t⟩

theorem complex_second_line (φ : Bidegree.Test Ω) (x v : H n) (z w : ℂ) :
    sndD (φ ∘ line x v) z w w = second φ (line x v z) (w • v) (w • v) := by
  have h : ContDiffAt ℝ 2 (⇑φ) (line x v z) := φ.contDiff.contDiffAt.of_le (by simp)
  rw [sndD_comp h (line_real _ _ _) w w,second_line,map_zero,zero_add,
    (Plurisubharmonic.line_deriv x v z).fderiv]
  rfl

theorem lap_slice (φ : Bidegree.Test Ω) (y : Model p) (t : ℂ) :
    Δ (φ ∘ slice β y) t = 4 * contractTest (dir β) φ (slice β y t) := by
  have hf : ContDiffAt ℝ 2 (⇑φ) (slice β y t) := φ.contDiff.contDiffAt.of_le (by simp)
  rw [contractTest_apply,← levi_matrix hf,levi_diag hf,slice_line,
    laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  change sndD _ _ 1 1 + sndD _ _ Complex.I Complex.I = _
  rw [complex_second_line,complex_second_line,one_smul]
  ring

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
