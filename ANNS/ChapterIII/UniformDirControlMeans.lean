module

public import ANNS.ChapterIII.UniformDirControlLocal

/-! # ANNS III.2.176. Comparing two choices of a mean on an overlap. -/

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
variable {c d : (X → ℝ) → ℝ} {K L : Set X}


namespace Controlled

theorem sq_split (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]

omit [TopologicalSpace X] [BorelSpace X] [SigmaCompactSpace X] in
theorem integral_le {μ : Measure X} {f g h : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (he : ∀ x,f x ≤ 2*(g x + h x)) :
    ∫ x, f x ∂μ ≤ 2*((∫ x, g x ∂μ) + ∫ x, h x ∂μ) := by
  have hu : Integrable (fun x => g x + h x) μ := hg.add hh
  rw [← integral_add hg hh,← integral_const_mul]
  exact integral_mono hf (hu.const_mul _) he

variable [T2Space X]

theorem int (hu : D.FiniteEnergy u) (hK : IsCompact K) (a : ℝ) :
    IntegrableOn (fun x => (u x-a)^2) K D.μ :=
  ((hu.cont.sub continuous_const).pow 2).continuousOn.integrableOn_compact hK

omit [T2Space X] in
theorem const_int (D : Surface A) (hK : IsCompact K) (a : ℝ) :
    IntegrableOn (fun _ => a) K D.μ := integrableOn_const hK.measure_lt_top.ne

theorem shift (hu : D.FiniteEnergy u) (hK : IsCompact K) (a b : ℝ) :
    D.deviation K u a ≤ 2 * (D.deviation K u b + D.μ.real K * (b-a)^2) := by
  have h := integral_le (int hu hK a) (int hu hK b) (const_int D hK ((b-a)^2))
    (fun x => by nlinarith [sq_split (u x - b) (b - a)])
  simpa only [setIntegral_const,smul_eq_mul,deviation] using h

theorem compare (hu : D.FiniteEnergy u) (hK : IsCompact K) (a b : ℝ) :
    D.μ.real K * (b-a)^2 ≤ 2 * (D.deviation K u a + D.deviation K u b) := by
  have h := integral_le (const_int D hK ((b-a)^2)) (int hu hK a) (int hu hK b)
    (fun x => by nlinarith [sq_split (u x - a) (b - u x)])
  simpa only [setIntegral_const,smul_eq_mul,deviation] using h

theorem monotone (hu : D.FiniteEnergy u) (hK : IsCompact K) (he : L ⊆ K) (a : ℝ) :
    D.deviation L u a ≤ D.deviation K u a :=
  setIntegral_mono_set (int hu hK a) (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ h => he h)

end Controlled

end Surface

end ANNS.ChapterIII.Uniformization
