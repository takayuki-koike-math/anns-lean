module

public import ANNS.ChapterIII.ParametrizedWeight
public import ANNS.ChapterIII.ExtensionDolbeault

/-! # ANNS III.2.100. The wedge on a proper parametrized sheet is the pushforward of its ordinary pullback current -/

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

theorem compact_wedge (hs : (U : Set (H n)) ⊆ B)
    (hu : Potential W (u ∘ F)) (η : Field (Test U) n) :
    action U ((h.family hc hi).wedge U (h.admissible hc hi hu)) η =
      (2:ℂ)^p * action W (current W (u ∘ F)) (h.pullTest (push (hs.trans hi) η)) := by
  rw [Family.wedge,dd_apply (Family.weighted_type _ _ _),Family.weighted_action,
    h.compact_value hc hi hs,push_derivative,push_derivative]
  exact h.restriction_action hu _

theorem from_pullback {S : Field (Current W) p} (hs : (U : Set (H n)) ⊆ B)
    (hu : Potential Ω u) (hp : Pull F (current Ω u) S)
    (η : Field (Test U) n) :
    ∃ ha : (h.family hc hi).Admissible u,
      action U ((h.family hc hi).wedge U ha) η =
        (2:ℂ)^p * action W S (h.pullTest (push (hs.trans hi) η)) := by
  obtain ⟨hh,rfl⟩ := hp.potential (u := u) ⟨hu,rfl⟩
  exact ⟨_,h.compact_wedge hc hi hs hh η⟩

end ProperParam

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
