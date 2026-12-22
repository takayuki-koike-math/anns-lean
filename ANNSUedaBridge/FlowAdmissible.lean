module

public import ANNSUedaBridge.FlowMinimum

/-! # ANNS V.3.6. The minimizing orbit is defined up to the point of contact. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Metric Pseudoconvexity
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}
open Real

variable {S}

theorem First.pass (h : S.First U R L n z w) {y v : ℂ} (hy : S.Row y) (hv : v ≠ 0)
    (hb : ‖v‖ ≤ R) (ht : S.score L m y v < S.score L n z w) :
    S.Pass U m y v := by
  by_contra hf
  exact ht.not_ge (h ⟨hy,hv,hb,hf⟩)

theorem Exit.positive (he : S.Exit U R n z w) (h : S.Core U R) : 0 < S.time n z := by
  obtain ⟨ha,hb⟩ := h w he.bound
  cases n with
  | zero =>
    exfalso
    exact he.fails ⟨fun m hm => by obtain rfl := Nat.eq_zero_of_le_zero hm; exact ha,
      hb z he.row⟩
  | succ n =>
    exact add_pos_of_pos_of_nonneg
      (mul_pos (by exact_mod_cast Nat.succ_pos n) S.upper) he.row.1

theorem First.admits (hf : S.First U R L n z w) (he : S.Exit U R n z w)
    (h : S.Core U R) (hc : S.Controlled U) : S.Admits n w := by
  cases n with
  | zero =>
    intro m hm
    obtain rfl := Nat.eq_zero_of_le_zero hm
    exact (h w he.bound).1
  | succ n =>
    have h' : S.Pass U n 0 w :=
      hf.pass S.row_zero he.ne he.bound (by
        unfold score time
        rw [Nat.cast_succ,Complex.zero_im]
        linarith [he.row.1,S.upper])
    exact h'.1.next (hc (0,S.orbit n w) ⟨S.row_strip S.row_zero,h'.1 _ le_rfl⟩ h'.2).2

theorem First.interior_of_lower (hf : S.First U R L n z w) (he : S.Exit U R n z w)
    (h : S.Core U R) {v : ℂ} {k : ℕ} (hv : S.Exit U R k 0 v)
    (ht : S.score L k 0 v < L * log R - R^2) : ‖w‖ < R := by
  obtain hw | hw := he.bound.eq_or_lt
  · have hl := (hf hv).trans_lt ht
    rw [score,hw] at hl
    linarith [he.positive h]
  exact hw

end Data

end
end ANNS.ChapterIV.Suspension
