module

public import ANNS.ChapterIII.LinearParamMeasure

/-! # ANNS III.2.101. Global linear integration current and its restrictions to the compact windows of III.2.100 -/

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

open PotentialCurrent Hypersurface OneOne Plurisubharmonic.Representation

namespace ProperParam

variable {L : H p →L[ℂ] H n} {g : H n → ℝ}

variable (h : ProperParam L ⊤ Ω) (he : MeasurableEmbedding L)
    (hg : LocallyIntegrableOn (g ∘ L) (univ : Set (H p)) MeasureTheory.volume)

include he hg in
theorem total_type : Bidimension p p (h.total g) := by
  intro j k hn η hη
  refine form_induction (fun θ ↦ h.total g θ = 0) ?_ (map_zero _) ?_ ?_ hη
  · intro φ A B
    rw [h.total_simple he hg,sample_apply,other_degree _ (basis_type A B) hn,zero_mul]
  · intro r t hr ht
    rw [map_add,hr,ht,add_zero]
  · intro c r hr
    rw [map_smul,hr,smul_zero]

def integration : Field (Current Ω) n :=
  reconstruct (h.total_continuous he hg)

theorem integration_action (η : Field (Test Ω) n) :
    action Ω (h.integration he hg) η = h.value g η := by
  rw [integration,action_reconstruct,h.total_apply hg]

theorem integration_type : h.integration he hg ∈ forms (Current Ω) n (n-p) (n-p) :=
  reconstruct_type _ (h.total_type he hg)

variable {B : Set (H n)} (hc : IsCompact B) (hi : B ⊆ Ω)

theorem compact_agrees (hs : (U : Set (H n)) ⊆ B)
    (hm : (h.family hc hi).L1 g) (η : Field (Test U) n) :
    action U ((h.family hc hi).weighted U hm) η =
      action Ω (h.integration he hg) (push (hs.trans hi) η) := by
  rw [Family.weighted_action,h.compact_value hc hi hs,h.integration_action]

theorem compact_dd (hs : (U : Set (H n)) ⊆ B)
    (hu : Potential ⊤ (u ∘ L)) (η : Field (Test U) n) :
    action U ((h.family hc hi).wedge U (h.admissible hc hi hu)) η =
      action Ω (dd (h.integration he (g := realValue u) hu.integrable))
        (push (hs.trans hi) η) := by
  rw [Family.wedge,dd_apply (Family.weighted_type _ _ _),dd_apply (h.integration_type _ _),
    h.compact_agrees he (g := realValue u) hu.integrable hc hi hs,push_derivative,push_derivative]

end ProperParam

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
