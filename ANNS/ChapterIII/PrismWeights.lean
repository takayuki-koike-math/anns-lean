module

public import ANNS.ChapterIII.PrismMarginal

/-! # Peeling the first common weight from the marginal distributions -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.Prism

variable {J : Type} {ι : J → Type} [∀ j, LinearOrder (ι j)]
    {s t : Finset (∀ j, ι j)} {w z : (∀ j, ι j) → ℝ}


variable {B : ∀ j, Finset (ι j)} {p : ∀ j, ι j → ℝ} {c : ℝ}

structure Mass (B : ∀ j, Finset (ι j)) (p : ∀ j, ι j → ℝ) (c : ℝ) : Prop where
  pos : ∀ j, ∀ a ∈ B j, 0 < p j a
  off : ∀ j a, a ∉ B j → p j a = 0
  total : ∀ j, ∑ a ∈ B j, p j a = c

theorem Mass.nonneg (h : Mass B p c) (j : J) (a : ι j) : 0 ≤ p j a := by
  by_cases ha : a ∈ B j
  · exact (h.pos j a ha).le
  exact (h.off j a ha).ge

omit [∀ j, LinearOrder (ι j)] in
theorem Mass.positive (h : Mass B p c) {j : J} (hj : (B j).Nonempty) : 0 < c :=
  (Finset.sum_pos (h.pos j) hj).trans_eq (h.total j)

omit [∀ j, LinearOrder (ι j)] in
theorem Mass.nonempty (h : Mass B p c) (hc : c ≠ 0) (j : J) : (B j).Nonempty := by
  by_contra hn
  exact hc (by simpa [Finset.not_nonempty_iff_eq_empty.mp hn] using (h.total j).symm)

variable [Fintype J] [Nonempty J]

theorem Mass.step (h : Mass B p c) (hc : c ≠ 0) :
    ∃ (v : ∀ j, ι j) (δ : ℝ) (D : ∀ j, Finset (ι j)) (q : ∀ j, ι j → ℝ),
      0 < δ ∧ (∀ j, v j ∈ B j) ∧ (∀ j, D j ⊆ B j) ∧
      (∀ j, ∀ a ∈ D j, v j ≤ a) ∧ (∃ j, v j ∉ D j) ∧
      (∑ j, (D j).card) < (∑ j, (B j).card) ∧
      Mass D q (c-δ) ∧
      ∀ j a, (if v j = a then δ else 0) + q j a = p j a := by
  let v := fun j => (B j).min' (h.nonempty hc j)
  have hv (j : J) : v j ∈ B j := Finset.min'_mem _ _
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ (fun j => p j (v j))
    Finset.univ_nonempty
  let δ := p k (v k)
  let q (j : J) (a : ι j) := p j a - if v j = a then δ else 0
  let D (j : J) := (B j).filter (fun a => 0 < q j a)
  have hs (j : J) : D j ⊆ B j := Finset.filter_subset _ _
  have ho (j : J) (a : ι j) (ha : a ∉ D j) : q j a = 0 := by
    by_cases he : a ∈ B j
    · have hh : q j a ≤ 0 := not_lt.mp fun h => ha (Finset.mem_filter.mpr ⟨he,h⟩)
      apply le_antisymm hh
      by_cases hv' : v j = a
      · subst a
        simpa [q,δ] using sub_nonneg.mpr (hk j (Finset.mem_univ _))
      simpa [q,hv'] using h.nonneg j a
    have hn : v j ≠ a := fun e => he (e ▸ hv j)
    simp [q,hn,h.off j a he]
  have hx : v k ∉ D k := by simp [D,q,δ]
  refine ⟨v,δ,D,q,h.pos _ _ (hv k),hv,hs,fun j a ha => Finset.min'_le _ _ (hs j ha),
    ⟨k,hx⟩,?_,⟨fun j a ha => (Finset.mem_filter.mp ha).2,ho,?_⟩,?_⟩
  · refine Finset.sum_lt_sum (fun j _ => Finset.card_le_card (hs j)) ⟨k,Finset.mem_univ _,?_⟩
    exact Finset.card_lt_card ⟨hs k,fun h => hx (h (hv k))⟩
  · intro j
    rw [Finset.sum_subset (hs j) (fun a _ ha => ho j a ha)]
    simp [q,Finset.sum_sub_distrib,h.total j,hv j]
  intro j a
  simp [q]

end ANNS.ChapterIII.Triangulations.Prism
