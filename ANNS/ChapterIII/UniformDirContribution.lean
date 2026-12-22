module

public import ANNS.ChapterIII.UniformDirArea

/-! # ANNS III.2.176. Integrating a density supported under one sheet. -/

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


namespace Dipole

variable (P : Dipole D p)

open Pole

def contribution (B : Sheet D.b p P.map) (q : ℂ → ℝ) : X → ℝ :=
  B.s.indicator (fun y => q (P.map y) * P.jac y)

variable [T1Space X]

theorem integral_sheet (B : Sheet D.b p P.map) {q : ℂ → ℝ} (hq : Measurable q)
    (h : support q ⊆ P.map '' B.s) :
    ∫ y, P.contribution B q y ∂D.μ = ∫ z, q z := by
  rw [contribution,integral_indicator B.isOpen.measurableSet,P.area_formula B hq]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    by_contra hn
    exact hz (h hn)

theorem integrable_sheet (B : Sheet D.b p P.map) {q : ℂ → ℝ} (hq : Measurable q)
    (h : support q ⊆ P.map '' B.s) (hne : (∫ z, q z) ≠ 0) :
    Integrable (P.contribution B q) D.μ := by
  by_contra he
  exact hne ((P.integral_sheet B hq h).symm.trans (integral_undef he))

end Dipole

end Surface

end ANNS.ChapterIII.Uniformization
