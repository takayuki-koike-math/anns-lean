module

public import ANNS.ChapterIII.UniformDirSubspace

/-! # ANNS III.2.176. The real Hilbert projection for the Dirichlet principle. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

theorem inner_re (a b : ℂ) : inner ℝ a b = (a * conj b).re := by
  rw [real_inner_eq_re_inner ℂ]
  change (b * conj a).re = _
  simp [mul_comm]

theorem integral_inner {Y Z : D.Hilbert} (hy : ⇑Y =ᵐ[D.μ] W) (hz : ⇑Z =ᵐ[D.μ] F) :
    inner ℝ Y Z = ∫ x,(W x * conj (F x)).re ∂D.μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hy,hz] with x ha hb
  rw [ha,hb,inner_re]

theorem integral_complex {Y Z : D.Hilbert} (hy : ⇑Y =ᵐ[D.μ] W) (hz : ⇑Z =ᵐ[D.μ] F) :
    inner ℂ Z Y = ∫ x,W x * conj (F x) ∂D.μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hy,hz] with x ha hb
  rw [ha,hb]
  rfl

/-- Project a square-integrable field onto the real closure of compact gradients.
The orthogonality assertion is written directly on representatives. -/
theorem project (hW : MemLp W 2 D.μ) :
    ∃ Z : D.Hilbert,Z ∈ D.exactSpace ∧ ∀ u : X → ℝ,D.Test u →
      (∫ x, ((W x - Z x) * conj (D.grad u x)).re ∂D.μ) = 0 := by
  let P := D.exactSpace
  let _ : CompleteSpace P := (Submodule.isClosed_topologicalClosure D.tests).completeSpace_coe
  let Y := hW.toLp W
  let Z := P.orthogonalProjectionOnto Y
  refine ⟨Z,Z.property,fun u hu => ?_⟩
  have hz := (P.mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal Y)
    hu.field (D.tests.le_topologicalClosure hu.in_tests)
  have he : ⇑(Y - P.starProjection Y) =ᵐ[D.μ] fun x => W x - Z.val x := by
    filter_upwards [Lp.coeFn_sub Y (P.starProjection Y),hW.coeFn_toLp] with x h hx
    exact h.trans (congrArg (fun z => z - Z.val x) hx)
  exact (integral_inner he hu.field_ae).symm.trans hz

end Surface

end ANNS.ChapterIII.Uniformization
