module

public import ANNS.ChapterIII.PositiveCoordinates

/-! # ANNS III.1, pp.374–375. Inertia is invariant under arbitrary complex change of basis -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Sylvester

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Hypersurface

variable {n m : ℕ} {r : Fin n → ℝ} {s : Fin m → ℝ} {A : Mat n} {B : Mat m}

theorem card_pos {r : Fin n → ℝ} {u : unitaryGroup (Fin n) ℂ}
    (hd : pull A u.val = diagonal (fun i ↦ (r i:ℂ))) :
    (inertia A).1 = Fintype.card (Pos r) := by
  have he : values A = values (diagonal fun i ↦ (r i : ℂ)) := by
    rw [← hd,values,values,charpoly_pull]
  rw [inertia,he,values_diagonal]
  simp only [Pos,Multiset.countP_map,Fintype.card_subtype]
  rfl

theorem positive_index (hA : A.IsHermitian) (hB : B.IsHermitian) (L : H n →ₗ[ℂ] H m)
    (he : ∀ u, h B (L u) (L u) = h A u u) : (inertia A).1 ≤ (inertia B).1 := by
  obtain ⟨U,r,hr,_⟩ := lemma_1_8 hA
  obtain ⟨V,s,hs,_⟩ := lemma_1_8 hB
  rw [card_pos hr,card_pos hs]
  apply pos_mono ((V.valᴴ).mulVecLin.comp (L.comp U.val.mulVecLin))
  intro u
  apply Complex.ofReal_injective
  rw [diagonal_energy,diagonal_energy,← hr,← hs,h_pull,h_pull]
  change h B (V.val *ᵥ (V.valᴴ *ᵥ L (U.val *ᵥ u))) (V.val *ᵥ (V.valᴴ *ᵥ L (U.val *ᵥ u))) = _
  rw [mulVec_mulVec,show V.val * V.valᴴ = 1 from V.property.2,one_mulVec,he]

theorem count_all (s : Multiset ℝ) :
    s.countP (0 < ·) + s.countP (· < 0) + s.countP (· = 0) = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rcases lt_trichotomy a 0 with ha|rfl|ha
    · simp [ha,ha.ne,not_lt.mpr ha.le]; omega
    · simp; omega
    · simp [ha,ha.ne',not_lt.mpr ha.le]; omega

theorem total (hA : A.IsHermitian) :
    (inertia A).1 + (inertia A).2.1 + (inertia A).2.2 = n := by
  rw [inertia,count_all,values_hermitian hA]
  simp

theorem positive_eq {B : Mat n} (hA : A.IsHermitian) (hB : B.IsHermitian) (L : H n ≃ₗ[ℂ] H n)
    (he : ∀ u, h B (L u) (L u) = h A u u) : (inertia A).1 = (inertia B).1 := by
  refine le_antisymm (positive_index hA hB L.toLinearMap he)
    (positive_index hB hA L.symm.toLinearMap ?_)
  intro u
  simpa using (he (L.symm u)).symm

theorem congruence {B : Mat n} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (L : H n ≃ₗ[ℂ] H n) (he : ∀ u, h B (L u) (L u) = h A u u) :
    inertia A = inertia B := by
  have hp := positive_eq hA hB L he
  have hn := positive_eq hA.neg hB.neg L (by
    intro u
    change h (-B) (L u) (L u) = h (-A) u u
    simpa only [h_matrix,neg_mulVec,dotProduct_neg,neg_inj] using
      (show (L u) ⬝ᵥ B *ᵥ star (L u) = u ⬝ᵥ A *ᵥ star u from
        by rw [← h_matrix,← h_matrix,he]))
  have ht (M : Mat n) (hm : M.IsHermitian) : (inertia (-M)).1 = (inertia M).2.1 := by
    simpa using congrArg Prod.fst (inertia_neg hm (show (-1:ℝ) < 0 by norm_num))
  rw [ht _ hA,ht _ hB] at hn
  have ha := total hA
  have hb := total hB
  exact Prod.ext hp (Prod.ext hn (by omega))

end ANNS.ChapterIII.Sylvester
