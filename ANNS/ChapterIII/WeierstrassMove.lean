module

public import ANNS.ChapterIII.WeierstrassStraighten

/-! # Matching two families of weakly ordered levels

Subtracting the first graph in each family preserves the coincidence
relation on all later graphs. At each step the two first gaps vanish
together or are both positive. They can therefore be matched by a
continuous shear even where the number of distinct levels changes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {X : Type} [TopologicalSpace X] {n : ℕ}

section

variable {g h : Fin (n+1) → X → ℝ}

theorem gaps_continuous (hg : ∀ i, Continuous (g i)) : ∀ i, Continuous (gaps g i) :=
  fun i => (hg i.succ).sub (hg 0)

omit [TopologicalSpace X] in
theorem gaps_monotone (mg : ∀ x, Monotone (fun i => g i x)) :
    ∀ x, Monotone (fun i => gaps g i x) := by
  intro x i j hij
  have h : i.succ ≤ j.succ := Nat.succ_le_succ (show i.val ≤ j.val from hij)
  exact sub_le_sub_right (mg x h) (g 0 x)

omit [TopologicalSpace X] in
theorem gaps_coincide (he : ∀ x i j, g i x = g j x ↔ h i x = h j x) :
    ∀ x i j, gaps g i x = gaps g j x ↔ gaps h i x = gaps h j x := by
  intro x i j
  simp only [gaps,sub_left_inj,he x i.succ j.succ]

omit [TopologicalSpace X] in
theorem gaps_pair (mg : ∀ x, Monotone (fun i => g i x)) (mh : ∀ x, Monotone (fun i => h i x))
    (he : ∀ x i j, g i x = g j x ↔ h i x = h j x) :
    ∀ x i, (gaps g i x = 0 ∧ gaps h i x = 0) ∨ (0 < gaps g i x ∧ 0 < gaps h i x) := by
  intro x i
  have hg : g 0 x ≤ g i.succ x := mg x (Fin.zero_le _)
  have hh : h 0 x ≤ h i.succ x := mh x (Fin.zero_le _)
  rcases hg.eq_or_lt with hz | hp
  · exact Or.inl ⟨sub_eq_zero.mpr hz.symm,sub_eq_zero.mpr ((he x _ _).mp hz).symm⟩
  exact Or.inr ⟨sub_pos.mpr hp,sub_pos.mpr (lt_of_le_of_ne hh (mt (he x _ _).mpr hp.ne))⟩

end

variable {g h : Fin n → X → ℝ}

/-- Match nonnegative levels while fixing every point at nonpositive height. -/
theorem move_levels_nonnegative (hg : ∀ i, Continuous (g i)) (hh : ∀ i, Continuous (h i))
    (mg : ∀ x, Monotone (fun i => g i x)) (mh : ∀ x, Monotone (fun i => h i x))
    (he : ∀ x i j, g i x = g j x ↔ h i x = h j x)
    (hp : ∀ x i, (g i x = 0 ∧ h i x = 0) ∨ (0 < g i x ∧ 0 < h i x)) :
    ∃ e : X × ℝ ≃ₜ X × ℝ, (∀ p, (e p).1 = p.1) ∧
      (∀ x t, t ≤ 0 → e (x,t) = (x,t)) ∧ ∀ x i, e (x,g i x) = (x,h i x) := by
  induction n with
  | zero => exact ⟨Homeomorph.refl _,fun _ => rfl,fun _ _ _ => rfl,fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨e,ef,el,es⟩ := ih (g := gaps g) (h := gaps h)
      (gaps_continuous hg) (gaps_continuous hh) (gaps_monotone mg) (gaps_monotone mh)
      (gaps_coincide he) (gaps_pair mg mh he)
    have pair (x : X) := hp x 0
    let d := fiberSubtract (hh 0)
    let E := (((shear (hg 0) (hh 0) pair).trans d).trans e).trans d.symm
    refine ⟨E,?_,?_,?_⟩
    · intro p
      exact (ef (d (shear (hg 0) (hh 0) pair p))).trans (shear_fst (hg 0) (hh 0) pair p)
    · intro x t ht
      have h0 : 0 ≤ h 0 x := (VerticalStep.nonneg (pair x)).2
      dsimp only [E,Homeomorph.trans_apply]
      rw [shear_left (hg 0) (hh 0) pair x t ht]
      change d.symm (e (x,t - h 0 x)) = _
      rw [el x _ (sub_nonpos.mpr (ht.trans h0))]
      exact Prod.ext rfl (sub_add_cancel _ _)
    intro x i
    have hi : g 0 x ≤ g i x := mg x (Fin.zero_le i)
    dsimp only [E,Homeomorph.trans_apply]
    rw [shear_right (hg 0) (hh 0) pair x _ hi]
    change d.symm (e (x,g i x - g 0 x + h 0 x - h 0 x)) = _
    rw [add_sub_cancel_right]
    cases i using Fin.cases with
    | zero =>
      rw [sub_self,el x 0 le_rfl]
      exact Prod.ext rfl (zero_add _)
    | succ j =>
      change d.symm (e (x,gaps g j x)) = _
      rw [es]
      exact Prod.ext rfl (sub_add_cancel _ _)

/-- The levels can have arbitrary signs, repeated values and partial collisions. -/
theorem move_levels (hg : ∀ i, Continuous (g i)) (hh : ∀ i, Continuous (h i))
    (mg : ∀ x, Monotone (fun i => g i x)) (mh : ∀ x, Monotone (fun i => h i x))
    (he : ∀ x i j, g i x = g j x ↔ h i x = h j x) :
    ∃ e : X × ℝ ≃ₜ X × ℝ, (∀ p, (e p).1 = p.1) ∧ ∀ x i, e (x,g i x) = (x,h i x) := by
  cases n with
  | zero => exact ⟨Homeomorph.refl _,fun _ => rfl,fun _ i => Fin.elim0 i⟩
  | succ n =>
    obtain ⟨e,ef,el,es⟩ := move_levels_nonnegative
      (gaps_continuous hg) (gaps_continuous hh) (gaps_monotone mg) (gaps_monotone mh)
      (gaps_coincide he) (gaps_pair mg mh he)
    let d := fiberSubtract (hh 0)
    refine ⟨((fiberSubtract (hg 0)).trans e).trans d.symm,fun p => ef (fiberSubtract (hg 0) p),?_⟩
    intro x i
    change d.symm (e (x,g i x - g 0 x)) = _
    cases i using Fin.cases with
    | zero =>
      rw [sub_self,el x 0 le_rfl]
      exact Prod.ext rfl (zero_add _)
    | succ j =>
      change d.symm (e (x,gaps g j x)) = _
      rw [es]
      exact Prod.ext rfl (sub_add_cancel _ _)

end ANNS.ChapterIII.Triangulations.WeierstrassLift
