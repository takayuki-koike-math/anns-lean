module

public import ANNS.ChapterIII.WeierstrassShear

/-! # Straightening ordered graphs over a common base

Subtract the first graph. For the remaining positive levels, move the
lowest one to the prescribed spacing and continue above that level.
This construction fixes the whole fiber wherever all levels coalesce
at zero and the spacing vanishes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {X : Type} [TopologicalSpace X] {m : ℕ} {r : X → ℝ}

def fiberSubtract (hr : Continuous r) : X × ℝ ≃ₜ X × ℝ where
  toFun p := (p.1,p.2 - r p.1)
  invFun p := (p.1,p.2 + r p.1)
  left_inv _ := Prod.ext rfl (sub_add_cancel _ _)
  right_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hr.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hr.comp continuous_fst))

def gaps (g : Fin (m+1) → X → ℝ) (i : Fin m) (x : X) : ℝ := g i.succ x - g 0 x

theorem gaps_data {g : Fin (m+1) → X → ℝ}
    (hg : ∀ j, Continuous (g j)) (hz : ∀ x, r x = 0 → ∀ i, g i x = 0)
    (hs : ∀ x, 0 < r x → StrictMono (fun i => g i x)) :
    (∀ j, Continuous (gaps g j)) ∧ (∀ x, r x = 0 → ∀ i, gaps g i x = 0) ∧
    (∀ x, 0 < r x → StrictMono (fun i => gaps g i x)) ∧
    (∀ x, 0 < r x → ∀ i, 0 < gaps g i x) := by
  refine ⟨fun j => (hg j.succ).sub (hg 0),?_,?_,?_⟩
  · intro x hx i
    rw [gaps,hz x hx i.succ,hz x hx 0,sub_self]
  · intro x hx i j hij
    have h : i.succ < j.succ := Nat.succ_lt_succ (show i.val < j.val from hij)
    exact sub_lt_sub_right (hs x hx h) (g 0 x)
  intro x hx i
  have h : (0 : Fin (m+1)) < i.succ := Nat.succ_pos i.val
  exact sub_pos.mpr (hs x hx h)

variable {g : Fin m → X → ℝ}

/-- The positive version also fixes every nonpositive height. -/
theorem straighten_positive (hr : Continuous r) (hr0 : ∀ x, 0 ≤ r x)
    (hg : ∀ j, Continuous (g j)) (hz : ∀ x, r x = 0 → ∀ i, g i x = 0)
    (hs : ∀ x, 0 < r x → StrictMono (fun i => g i x))
    (hp : ∀ x, 0 < r x → ∀ i, 0 < g i x) :
    ∃ e : X × ℝ ≃ₜ X × ℝ, (∀ p, (e p).1 = p.1) ∧
      (∀ x, r x = 0 → ∀ t, e (x,t) = (x,t)) ∧
      (∀ x t, t ≤ 0 → e (x,t) = (x,t)) ∧
      ∀ x i, e (x,g i x) = (x, ((i.val : ℝ) + 1) * r x) := by
  induction m with
  | zero =>
    exact ⟨Homeomorph.refl _,fun _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,
      fun _ i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨hc,h0,hm,hpos⟩ := gaps_data hg hz hs
    obtain ⟨e,he,he0,hel,hes⟩ := ih (g := gaps g) hc h0 hm hpos
    have hpair (x : X) : (g 0 x = 0 ∧ r x = 0) ∨ (0 < g 0 x ∧ 0 < r x) := by
      rcases (hr0 x).eq_or_lt with h | h
      · exact Or.inl ⟨hz x h.symm 0,h.symm⟩
      exact Or.inr ⟨hp x h 0,h⟩
    let d := fiberSubtract hr
    let E := (((shear (hg 0) hr hpair).trans d).trans e).trans d.symm
    have left (x : X) (t : ℝ) (ht : t ≤ 0) : E (x,t) = (x,t) := by
      dsimp only [E,Homeomorph.trans_apply]
      rw [shear_left (hg 0) hr hpair x t ht]
      change d.symm (e (x,t - r x)) = _
      rw [hel x _ (sub_nonpos.mpr (ht.trans (hr0 x)))]
      exact Prod.ext rfl (sub_add_cancel _ _)
    have right (x : X) (t : ℝ) (ht : g 0 x ≤ t) :
        E (x,t) = d.symm (e (x,t - g 0 x)) := by
      dsimp only [E,Homeomorph.trans_apply]
      rw [shear_right (hg 0) hr hpair x t ht]
      change d.symm (e (x,t - g 0 x + r x - r x)) = _
      rw [add_sub_cancel_right]
    refine ⟨E,?_,?_,left,?_⟩
    · intro p
      exact (he (d (shear (hg 0) hr hpair p))).trans (shear_fst (hg 0) hr hpair p)
    · intro x hx t
      rcases le_total t 0 with ht | ht
      · exact left x t ht
      rw [right x t ((hz x hx 0).le.trans ht),he0 x hx]
      change (x,t - g 0 x + r x) = _
      rw [hz x hx 0,hx,sub_zero,add_zero]
    intro x i
    have hi : g 0 x ≤ g i x := by
      rcases (hr0 x).eq_or_lt with h | h
      · rw [hz x h.symm 0,hz x h.symm i]
      exact (hs x h).monotone (Fin.zero_le i)
    rw [right x _ hi]
    cases i using Fin.cases with
    | zero =>
      rw [sub_self,hel x 0 le_rfl]
      change (x,0 + r x) = _
      simp
    | succ j =>
      change d.symm (e (x,gaps g j x)) = _
      rw [hes]
      change (x,((j.val : ℝ) + 1) * r x + r x) = _
      rw [Fin.val_succ,Nat.cast_add,Nat.cast_one,add_mul ((j.val : ℝ) + 1) 1,one_mul]

/-- Send the ordered graphs to heights zero, r, ..., (m-1)r. -/
theorem straighten (hr : Continuous r) (hr0 : ∀ x, 0 ≤ r x)
    (hg : ∀ j, Continuous (g j)) (hz : ∀ x, r x = 0 → ∀ i, g i x = 0)
    (hs : ∀ x, 0 < r x → StrictMono (fun i => g i x)) :
    ∃ e : X × ℝ ≃ₜ X × ℝ, (∀ p, (e p).1 = p.1) ∧
      (∀ x, r x = 0 → ∀ t, e (x,t) = (x,t)) ∧
      ∀ x i, e (x,g i x) = (x, (i.val : ℝ) * r x) := by
  cases m with
  | zero => exact ⟨Homeomorph.refl _,fun _ => rfl,fun _ _ _ => rfl,fun _ i => Fin.elim0 i⟩
  | succ m =>
    obtain ⟨hc,h0,hm,hpos⟩ := gaps_data hg hz hs
    obtain ⟨e,he,he0,hel,hes⟩ := straighten_positive hr hr0 hc h0 hm hpos
    refine ⟨(fiberSubtract (hg 0)).trans e,fun p => he (fiberSubtract (hg 0) p),?_,?_⟩
    · intro x hx t
      change e (x,t - g 0 x) = _
      rw [hz x hx 0,sub_zero,he0 x hx]
    intro x i
    change e (x,g i x - g 0 x) = _
    cases i using Fin.cases with
    | zero =>
      rw [sub_self,hel x 0 le_rfl]
      simp
    | succ j =>
      rw [Fin.val_succ,Nat.cast_add,Nat.cast_one]
      exact hes x j

end ANNS.ChapterIII.Triangulations.WeierstrassLift
