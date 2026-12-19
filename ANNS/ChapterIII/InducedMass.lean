module

public import ANNS.ChapterIII.FrameWeight
public import ANNS.ChapterIII.TruncatedFunction

/-! # ANNS III.2.100. Finite integration in source charts with the induced Euclidean density -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

/-- A compact piece upstairs. The derivative and the source chart will be supplied
by the integration atlas of III.2.96. The weight is a partition of unity factor. -/
structure Piece (p n : ℕ) where
  box : Set (Model p)
  compact : IsCompact box
  F : Model p → H n
  L : Model p → H p →L[ℂ] H n
  w : Model p → ℝ
  point : ContinuousOn F box
  frame : ContinuousOn L box
  weight : ContinuousOn w box
  nonneg : ∀ z ∈ box,0 ≤ w z

namespace Piece

variable (P : Piece p n)

def mass (g : H n → ℝ) (z : Model p) := g (P.F z) * J (P.L z)

def L1 (g : H n → ℝ) : Prop := IntegrableOn (P.mass g) P.box MeasureTheory.volume

structure Admissible (u : H n → WithBot ℝ) : Prop where
  finite : ∀ᵐ z ∂MeasureTheory.volume.restrict P.box,J (P.L z) ≠ 0 → u (P.F z) ≠ ⊥
  integrable : P.L1 (realValue u)

theorem of_continuous (hg : ContinuousOn g U) (hf : MapsTo P.F P.box U) : P.L1 g :=
  ((hg.comp P.point hf).mul (J_continuous.comp_continuousOn P.frame)).integrableOn_compact
    P.compact

theorem one : P.L1 (fun _ ↦ 1) :=
  P.of_continuous (U := ⊤) continuousOn_const (fun _ _ ↦ trivial)

theorem absolute (g : H n → ℝ) :
    P.L1 g ↔ IntegrableOn (fun z ↦ |g (P.F z)| * J (P.L z)) P.box MeasureTheory.volume ∧
      AEStronglyMeasurable (P.mass g) (MeasureTheory.volume.restrict P.box) := by
  have he : (fun z ↦ |g (P.F z)| * J (P.L z)) = fun z ↦ ‖P.mass g z‖ := by
    funext z
    rw [mass,Real.norm_eq_abs,abs_mul,abs_of_nonneg (J_nonneg _)]
  rw [he]
  exact ⟨fun h ↦ ⟨Integrable.norm h,h.1⟩,fun h ↦ Integrable.mono' h.1 h.2
    (Eventually.of_forall fun _ ↦ le_rfl)⟩

end Piece

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
