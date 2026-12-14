module

public import ANNS.ChapterI.OpenRegularCurrents
public import ANNS.ChapterI.CurrentMayerVietoris

/-! # I.8.53: integration commutes with actual restrictions

The current restriction is the transpose of LF-continuous extension by
zero. The primal restriction is the actual open-form restriction. Equality
follows from equality of the genuine wedge integrands on test support.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.OpenEuclideanForms
open ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {p q : ℕ} (U V : Opens E) (b : Module.Basis (Fin p ⊕ Fin q) ℝ E)

omit [FiniteDimensional ℂ F] in
theorem regularCurrent_restriction (h : U ≤ V) (α : Space (F := F) V p) :
    CurrentMayerVietoris.restriction U V q h (regularCurrent μ V b α)=
      regularCurrent μ U b (OpenFormRestriction.restriction U V h α) := by
  apply ContinuousLinearMap.ext
  intro β
  change regularCurrent μ V b α (CompactFormInclusion.inclusion U V h β)=_
  rw [regularCurrent_apply,regularCurrent_apply]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only
  change (wedgeAlgebraic (α.val x) (β x)) b = _
  by_cases hx : x ∈ U
  · rw [OpenFormRestriction.restriction_apply U V h α hx]
  · rw [β.zero_on_compl hx]
    simp only [Pi.zero_apply,← coefficient_eq_wedge,map_zero]

omit [FiniteDimensional ℂ F] in
theorem regularCurrent_pairRestriction (α : Space (F := F) (U ⊔ V) p) :
    CurrentMayerVietoris.pairRestriction U V q (regularCurrent μ (U ⊔ V) b α)=
      (regularCurrent μ U b ((OpenFormRestriction.diagonal U V p α).1),
       regularCurrent μ V b ((OpenFormRestriction.diagonal U V p α).2)) := by
  apply Prod.ext
  · exact regularCurrent_restriction μ U (U ⊔ V) b le_sup_left α
  · exact regularCurrent_restriction μ V (U ⊔ V) b le_sup_right α

omit [FiniteDimensional ℂ F] in
theorem regularCurrent_difference (α : Space (F := F) U p × Space (F := F) V p) :
    CurrentMayerVietoris.difference U V q (regularCurrent μ U b α.1,regularCurrent μ V b α.2)=
      regularCurrent μ (U ⊓ V) b (OpenFormRestriction.difference U V p α) := by
  change CurrentMayerVietoris.restriction (U ⊓ V) U q inf_le_left (regularCurrent μ U b α.1)-
    CurrentMayerVietoris.restriction (U ⊓ V) V q inf_le_right (regularCurrent μ V b α.2)=_
  rw [regularCurrent_restriction,regularCurrent_restriction]
  let L := regularCurrentLM (F := F) μ (U ⊓ V) b
  let u := OpenFormRestriction.restriction (U ⊓ V) U inf_le_left α.1
  let v := OpenFormRestriction.restriction (U ⊓ V) V inf_le_right α.2
  change L u-L v=L (u-v)
  rw [sub_eq_add_neg,sub_eq_add_neg,← neg_one_smul ℂ v,L.map_add,L.map_smul,neg_one_smul]

end ANNS.OpenEuclideanForms
