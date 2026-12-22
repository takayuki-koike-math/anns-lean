module

public import ANNS.ChapterIII.UniformDirControlRelative

/-! # ANNS III.2.176. The dipole admits compact gradient approximations fixed on compact sets. -/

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

theorem correction_energy : D.FiniteEnergy P.correction :=
  ⟨P.smooth,(Lp.memLp P.Y).ae_eq P.agrees.symm⟩

/-- Fix the correction, up to one additive constant, on an arbitrary compact set. -/
theorem relative [T2Space X] [ConnectedSpace X] (hk : IsCompact S) {ε : ℝ} (he : 0 < ε) :
    ∃ v : X → ℝ, ∃ a : ℝ,D.Test v ∧ D.total (v-P.correction) < ε ∧
      ∀ x ∈ S,v =ᶠ[𝓝 x] fun y => P.correction y + a :=
  Controlled.relative P.correction_energy P.exactField P.agrees.symm hk he

theorem measurable [T1Space X] : Measurable P.map := by
  apply measurable_of_measurable_on_compl_singleton p
  exact (continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn P.map {x | x ≠ p} from
      fun _ h => (P.regular h).continuousAt.continuousWithinAt)).measurable

def jac (P : Dipole D p) (x : X) := ‖D.grad P.real x‖ ^ 2

theorem jac_measurable [T1Space X] : Measurable P.jac :=
  (measurable_grad_off (fun _ h => P.real_smooth h)).norm.pow_const _

end Dipole

end Surface

end ANNS.ChapterIII.Uniformization
