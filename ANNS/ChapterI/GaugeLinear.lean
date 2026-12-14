module

public import ANNS.ChapterI.GaugeClassification
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.Complex.Basic

/-! # ANNS Lemma I.7.35 — rank r complex vector bundles via GLᵣ(ℂ)
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Vector

open Matrix
open scoped MatrixGroups
variable (X : Type u) [TopologicalSpace X] (r : ℕ)

abbrev GLr := GL (Fin r) ℂ
abbrev Model := Fin r → ℂ

theorem action (g : GLr r) (x : Model r) :
    g • x = g.val *ᵥ x := rfl

scoped instance continuous : ContinuousSMul (GLr r) (Model r) where
  continuous_smul := (Units.continuous_val.comp continuous_fst).matrix_mulVec continuous_snd

scoped instance faithful : FaithfulSMul (GLr r) (Model r) where
  eq_of_smul_eq_smul h := Units.ext (Matrix.ext_of_mulVec_single fun i ↦ h (Pi.single i 1))

theorem action_linear (g : GLr r) :
    ∃ e : Model r ≃ₗ[ℂ] Model r, ∀ x, e x = g • x := by
  refine ⟨LinearEquiv.ofBijective g.val.mulVecLin (MulAction.bijective g),fun _ ↦ rfl⟩

/-- Rank r bundles in the sense of §7.7, with the usual matrix action, including rank zero. -/
abbrev Classes := BundleClasses X (GLr r) (Model r)

/-- ANNS I.7.35, the vector bundle specialization of I.7.26. -/
def lemma_7_35 : Classes X r ≃ DataClasses X (GLr r) :=
  mini_exercise_7_26 X (GLr r) (Model r)

end ANNS.CousinData.Vector
