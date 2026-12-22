module

public import ANNS.ChapterIII.UniformDirMeasurable
public import ANNS.ChapterIII.UniformDirHolomorphic

/-! # ANNS III.2.176. Dirichlet test functions have square-integrable gradients. -/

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

structure Test (D : Surface A) (u : X → ℝ) : Prop where
  smooth : ∀ x,D.C u x
  compact : HasCompactSupport u

theorem Test.zero (D : Surface A) : D.Test 0 :=
  ⟨fun _ => C.const D 0,HasCompactSupport.zero⟩

theorem Test.add (hu : D.Test u) (hv : D.Test v) : D.Test (u+v) :=
  ⟨fun x => (hu.smooth x).add (hv.smooth x),hu.compact.add hv.compact⟩

theorem Test.smul (hu : D.Test u) (r : ℝ) : D.Test (r • u) :=
  ⟨fun x => (hu.smooth x).const_smul r,hu.compact.smul_left (f:=fun _ => r)⟩

theorem support_grad (D : Surface A) (u : X → ℝ) : tsupport (D.grad u) ⊆ tsupport u :=
  closure_minimal (fun _ h => Classical.byContradiction fun he => h (D.grad_out he)) (isClosed_tsupport _)

theorem Test.grad_compact (hu : D.Test u) : HasCompactSupport (D.grad u) :=
  (show IsCompact (tsupport u) from hu.compact).of_isClosed_subset (isClosed_tsupport _) (D.support_grad _)

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

omit [SigmaCompactSpace X] in
theorem grad_measurable (hu : ∀ x,D.C u x) : Measurable (D.grad u) := by
  simpa using grad_on MeasurableSet.univ (fun y _ => hu y)

theorem Test.mem (hu : D.Test u) : MemLp (D.grad u) 2 D.μ := by
  apply (memLp_two_iff_integrable_sq_norm (grad_measurable hu.smooth).aestronglyMeasurable).mpr
  have hc : Continuous (fun x => ‖D.grad u x‖) :=
    continuous_iff_continuousAt.mpr (fun _ => cont_length (Eventually.of_forall hu.smooth))
  apply (hc.pow 2).integrable_of_hasCompactSupport
  exact hu.grad_compact.mono (fun x h he => h (by change ‖D.grad u x‖ ^ 2 = 0; simp [he]))

end Surface

end ANNS.ChapterIII.Uniformization
