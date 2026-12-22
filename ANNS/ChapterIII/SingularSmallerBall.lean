module

public import ANNS.ChapterIII.SingularRegularization

/-! # ANNS III.2.112. The same approximants preserve any constant bound on every smaller concentric ball -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open MeasureTheory Metric Function ComplexTangent Bidegree TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology ENNReal ContDiff CompactlySupported ComplexOrder ComplexConjugate

open Positivity OneOne Levi Hypersurface Jet MeasureCoefficients TensorProduct Complex
open scoped TensorProduct

variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℝ} {x v : H n}

open Mollifier
open scoped Convolution
variable {s t r : ℝ} {g : H n → ℝ} {u : H n → WithBot ℝ} {V U : Set (H n)}

variable {B : H n → ℝ}

theorem smaller_ball (hf : LocallyIntegrableOn f Ω volume) (hu : RepOn Ω f u)
    (hb : DominatesTrace Ω f B)
    {R : ℝ} (hr : r < R) (hR : closedBall x R ⊆ Ω) :
    Regularizes (ball x r) f u B
      (fun j ↦ smooth (radius ((R-r)/2) j) ((closedBall x R).indicator f)) := by
  let d := (R-r)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hr)
  have hw : Room (ball x r) d (ball x (r+d)) := nested _ le_rfl
  have ht : Room (ball x (r+d)) d (closedBall x R) := room_ball _ (by unfold d; linarith)
  have he : EqOn ((closedBall x R).indicator f) f (closedBall x R) :=
    fun _ hz ↦ indicator_of_mem hz _
  have hk := isCompact_closedBall x R
  have hg := ((integrable_indicator_iff hk.measurableSet).mpr
    (hf.integrableOn_compact_subset hR hk)).locallyIntegrable
  refine regularizes_on hu hb hg isOpen_ball hd ?_ hw
    ((ht.subset hd.le).trans hR) (he.mono (ht.subset hd.le))
  exact fun t h₀ h₁ ↦ psh_smoothed_on hg ((weak_iff hf).mpr ⟨_,hu⟩) h₀ isOpen_ball
    (ht.mono h₁) hR he

end ANNS.ChapterIII.Plurisubharmonic.Representation
