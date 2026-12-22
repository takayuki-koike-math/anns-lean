module

public import ANNS.ChapterIII.OrthantNormalize

/-! # Bounding simplex labels over a surviving barycentric coordinate -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Orthant

open Prism

variable {D : Set ι} {t r : Finset ι} {x y : ι → ℝ}


def box (t : Finset ι) (N : ℕ) : Set (Label ι) :=
  {v | base v ∈ t ∧ (∀ i, level i v ≤ N) ∧ ∀ i ∉ t, level i v = 0}

theorem finite_box (t : Finset ι) (N : ℕ) : (box t N).Finite := by
  let f (v : box t N) : (↥t) × (↥t → Fin (N+1)) :=
    (⟨_,v.property.1⟩,fun i => ⟨_,Nat.lt_succ_of_le (v.property.2.1 i.val)⟩)
  have hi : Injective f := by
    intro v u h
    apply Subtype.ext
    funext j
    cases j with
    | none => exact congrArg Subtype.val (congrArg Prod.fst h)
    | some i =>
      by_cases ht : i ∈ t
      · exact congrArg Fin.val (congrFun (congrArg Prod.snd h) ⟨i,ht⟩)
      exact (v.property.2.2 i ht).trans (u.property.2.2 i ht).symm
  exact Finite.of_injective f hi

variable [LinearOrder ι] {s u : Finset (Label ι)} {w z : Label ι → ℝ}

theorem bounded (hs : Valid D s) (ha : Above t s) (hw : w ∈ closedFace s)
    {i : ι} (hi : i ∉ D) {ε : ℝ} (hε : 0 < ε) (h : ε ≤ project D t s w i) :
    ∀ v ∈ s, v ∈ box t ⌈1/ε+1⌉₊ := by
  have ht : total D t s w ≤ 1 / ε := by
    apply (le_div_iff₀' hε).mpr
    exact ((le_div_iff₀ (total_pos hs ha hw)).mp h).trans (raw_le_one hs ha hw hi)
  intro v hv
  refine ⟨ha.start _ hv,?_,ha.off _ hv⟩
  intro j
  by_cases hj : j ∈ D
  · have hb := Intervals.bound (hs.small j) hw hv
    have hl := raw_le D ha hw j
    rw [raw,ite_eq_left hj] at hl
    exact Nat.cast_le.mp ((hb.trans (add_le_add_left (hl.trans ht) 1)).trans (Nat.le_ceil _))
  rw [hs.off _ hv _ hj]
  exact Nat.zero_le _

theorem raw_positive (D : Set ι) (hw : Carried w s) (hz : Carried z s) (i : ι)
    (he : 0 < raw D s w i) : 0 < raw D s z i := by
  by_cases hi : i ∈ D
  · rw [raw,ite_eq_left hi] at he ⊢
    by_cases h : ∀ v ∈ s, level i v = 0
    · exact (he.ne' (height_zero h)).elim
    obtain ⟨v,hv,hn⟩ := not_forall.mp h |>.imp fun _ h => not_forall.mp h
    exact Finset.sum_pos' (fun _ _ => mul_nonneg (hz.1.1 _) (Nat.cast_nonneg _))
      ⟨v,hv,mul_pos (hz.2 _ hv) (by exact_mod_cast Nat.pos_of_ne_zero hn)⟩
  rw [raw,ite_eq_right hi] at he ⊢
  exact (marginal_carried hz none).2 _ (by_contra fun h =>
    he.ne' ((marginal_face hw.1 none).2.1 _ h))

end Orthant
end ANNS.ChapterIII.Triangulations
