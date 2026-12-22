module

public import ANNS.ChapterIII.UniformDirTruncate

/-! # ANNS III.2.176. The compactly supported Cauchy–Riemann defect of the singular trial function. -/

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

namespace Source

variable {H : X → ℂ} (L : D.Source p H)


include L in
theorem compact_re : HasCompactSupport (fun x => (H x).re) :=
  L.compact.mono fun _ h he => h (by simp [he])

include L in
theorem compact_im : HasCompactSupport (fun x => (H x).im) :=
  L.compact.mono fun _ h he => h (by simp [he])

def defect (D : Surface A) (p : X) (H : X → ℂ) : X → ℂ :=
  ({p}ᶜ : Set X).indicator (fun x =>
    D.grad (fun y => (H y).re) x - Complex.I * D.grad (fun y => (H y).im) x)

theorem defect_eq (D : Surface A) (H : X → ℂ) (hx : x ≠ p) : defect D p H x =
    D.grad (fun y => (H y).re) x - Complex.I * D.grad (fun y => (H y).im) x :=
  indicator_of_mem hx _

include L in
theorem defect_zero : defect D p H =ᶠ[𝓝 p] 0 := by
  filter_upwards [L.near_good] with x hx
  by_cases he : x = p
  · subst x
    simp [defect]
  rw [defect_eq D H he,D.cr (hx he),← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,
    one_mul,sub_self]
  rfl

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

include L in
theorem defect_mem [T2Space X] : MemLp (defect D p H) 2 D.μ := by
  obtain ⟨S,he,ho,hp⟩ := _root_.mem_nhds_iff.mp L.defect_zero
  have h1 := mem_off L.compact_re (fun x hx => (L.smooth x hx).re) ho.isClosed_compl
    (show p ∉ Sᶜ from fun h => h hp)
  have h2 := mem_off L.compact_im (fun x hx => (L.smooth x hx).im) ho.isClosed_compl
    (show p ∉ Sᶜ from fun h => h hp)
  apply ((memLp_indicator_iff_restrict ho.measurableSet.compl.nullMeasurableSet).mpr
    (h1.sub (h2.const_mul Complex.I))).ae_eq
  filter_upwards with x
  by_cases h : x ∈ S
  · rw [indicator_of_notMem (show x ∉ Sᶜ from fun hn => hn h)]
    exact (he h).symm
  rw [indicator_of_mem (show x ∈ Sᶜ from h)]
  exact (defect_eq D H (show x ≠ p from fun e => h (e.symm ▸ hp))).symm

end Source

end Surface

end ANNS.ChapterIII.Uniformization
