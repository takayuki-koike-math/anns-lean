module

public import ANNSUedaBridge.Koike410PWindows
public import ANNSUedaBridge.Koike410PFinite

/-! # ANNS V.4.10. A complex atlas containing the entire affine locus and all charts at infinity -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

open Patching

variable [Nonempty Y] [T2Space X] [T2Space Y] (D : Presentation B J L)

def piece : Option J → Piece (Total D)
  | none => modelPiece B (finite D)
  | some i => modelPiece (A.prod line) (chart D i)

theorem fits_piece (i : Option J) : Fits (piece D i) := by
  cases i with
  | none => exact fits B (finite D)
  | some i => exact fits (A.prod line) (chart D i)

theorem covers (z : Total D) : ∃ i, z ∈ (piece D i).e.source := by
  rcases dichotomy D z with h | e
  · exact ⟨none,show z ∈ (finite D).source from (finite_source D).symm ▸ h⟩
  obtain ⟨i,hi⟩ := D.covers (base D z)
  refine ⟨some i,?_⟩
  change z ∈ (chart D i).source
  exact e ▸ ((infinity_source _).mpr hi : infinity D (base D z) ∈ (chart D i).source)

theorem changes (i j : Option J) : (piece D i).Compatible (piece D j) := by
  cases i with
  | none =>
    cases j with
    | none => exact Piece.self _
    | some j =>
      exact compatible (e := finite D) (f := chart D j)
        fun _ _ h => to_reciprocal h
  | some i =>
    cases j with
    | none =>
      exact compatible (e := chart D i) (f := finite D)
        fun _ hp h => from_reciprocal ((target_iff _).mp hp) h
    | some j =>
      exact compatible (e := chart D i) (f := chart D j)
        fun _ hp h => regular_change ((target_iff _).mp hp) h

def patches : Cover (Total D) (Option J) where
  patch := piece D
  cover := covers D
  compat := changes D

theorem gluing : ∃ H : Atlas (Total D), ∀ i, Adapts H (piece D i) :=
  adapted (patches D) (fits_piece D)

def atlas : Atlas (Total D) := (gluing D).choose

theorem affine_regular : B.Regular (atlas D) (embed D) :=
  fun y => ((gluing D).choose_spec none).2 y (show y ∈ (finite D).target from trivial)

variable {D}

theorem regular_finite {z : Total D} (h : z ∈ range (embed D)) :
    (atlas D).RegularAt B (finite D) z := by
  rw [← finite_source] at h
  exact ((gluing D).choose_spec none).1 z h

theorem regular_chart {z : Total D} (h : z ∈ (chart D i).source) :
    (atlas D).RegularAt (A.prod line) (chart D i) z :=
  ((gluing D).choose_spec (some i)).1 z h

theorem regular_param {p : X × ℂ} (h : p.1 ∈ D.U i) :
    (A.prod line).RegularAt (atlas D) (param D i) p :=
  ((gluing D).choose_spec (some i)).2 p ((target_iff _).mpr h)

end Projective

end
end ANNS.ChapterV.Affine
