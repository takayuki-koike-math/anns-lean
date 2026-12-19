module

public import ANNS.ChapterIII.CompactParametrization
public import ANNS.ChapterIII.ParametrizedAction

/-! # ANNS III.2.100. Identification of the compact piece with the ordinary integral of the pulled back form -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

namespace ProperParam

open PotentialCurrent Hypersurface OneOne

variable (h : ProperParam F W Ω) {v' : H p → WithBot ℝ} {g : H n → ℝ}

variable {B : Set (H n)} (hc : IsCompact B) (hi : B ⊆ Ω)

theorem compact_value (hs : (U : Set (H n)) ⊆ B)
    (hg : (h.family hc hi).L1 g) (η : Field (Test U) n) :
    (h.family hc hi).functional U hg η =
      h.value g (push (hs.trans hi) η) := by
  let P := h.piece hc hi
  let D := (W : Set (H p)) ∩ F ⁻¹' B
  let e := Atlas.Paired.join p
  have hf : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [Family.functional_apply]
  change (∑ _i : Unit, P.integral (hg ()) η) = _
  rw [Fintype.sum_unique,value]
  symm
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero W.isOpen.measurableSet
    (show D ⊆ W from inter_subset_left) (by
      intro z hz
      have hz' : F z ∉ U := fun h' ↦ hz.2 ⟨hz.1,hs h'⟩
      rw [ev_push,Frame.ev_zero _ hz',map_zero,mul_zero])]
  rw [← (paired_lebesgue p).setIntegral_preimage_emb hf]
  change _ = ∫ z in e ⁻¹' D,P.atPoint g η z
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [Piece.atPoint]
  rw [ev_push,show P.w z = 1 from rfl,Complex.ofReal_one,one_mul]
  rfl

end ProperParam

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
