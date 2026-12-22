module

public import ANNS.ChapterIII.WeierstrassTrackedShear

/-! # Tracking the entire ordered-level homeomorphism -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {X : Type} [TopologicalSpace X] {n : ℕ}

def Moves (g h : Fin n → X → ℝ) (e : X × ℝ ≃ₜ X × ℝ) : Prop :=
  ∀ (D G : Type) [TopologicalSpace D] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (a : D → G) (p : D → X) (t : D → ℝ),
    (∀ i, Known a (fun y => g i (p y))) → (∀ i, Known a (fun y => h i (p y))) →
    Known a t → Known a (fun y => (e (p y,t y)).2)

variable {g h : Fin n → X → ℝ}

/-- Match nonnegative levels while fixing every point at nonpositive height. -/
theorem tracked_move_levels_nonnegative (hg : ∀ i, Continuous (g i)) (hh : ∀ i, Continuous (h i))
    (mg : ∀ x, Monotone (fun i => g i x)) (mh : ∀ x, Monotone (fun i => h i x))
    (he : ∀ x i j, g i x = g j x ↔ h i x = h j x)
    (hp : ∀ x i, (g i x = 0 ∧ h i x = 0) ∨ (0 < g i x ∧ 0 < h i x)) :
    ∃ e : X × ℝ ≃ₜ X × ℝ, Moves g h e ∧ (∀ p, (e p).1 = p.1) ∧
      (∀ x t, t ≤ 0 → e (x,t) = (x,t)) ∧ ∀ x i, e (x,g i x) = (x,h i x) := by
  induction n with
  | zero => exact ⟨Homeomorph.refl _,fun _ _ _ _ _ _ _ _ _ _ _ ht => ht,fun _ => rfl,fun _ _ _ => rfl,fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨e,et,ef,el,es⟩ := ih (g := gaps g) (h := gaps h)
      (gaps_continuous hg) (gaps_continuous hh) (gaps_monotone mg) (gaps_monotone mh)
      (gaps_coincide he) (gaps_pair mg mh he)
    have pair (x : X) := hp x 0
    let d := fiberSubtract (hh 0)
    let E := (((shear (hg 0) (hh 0) pair).trans d).trans e).trans d.symm
    refine ⟨E,?_,?_,?_,?_⟩
    · intro D G _ _ _ _ a p t h₁ h₂ ht
      have hm := (h₁ 0).move (h₂ 0) ht (fun x => pair (p x))
      have hu := et D G a p _ (fun i => (h₁ i.succ).sub (h₁ 0))
        (fun i => (h₂ i.succ).sub (h₂ 0)) (hm.sub (h₂ 0))
      refine Eq.mp (congrArg (Known a) ?_) (hu.add (h₂ 0))
      funext y
      exact congrArg (fun z => _ + h 0 z) (ef (d (shear (hg 0) (hh 0) pair (p y,t y)))).symm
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
theorem tracked_move_levels (hg : ∀ i, Continuous (g i)) (hh : ∀ i, Continuous (h i))
    (mg : ∀ x, Monotone (fun i => g i x)) (mh : ∀ x, Monotone (fun i => h i x))
    (he : ∀ x i j, g i x = g j x ↔ h i x = h j x) :
    ∃ e : X × ℝ ≃ₜ X × ℝ, Moves g h e ∧ (∀ p, (e p).1 = p.1) ∧ ∀ x i, e (x,g i x) = (x,h i x) := by
  cases n with
  | zero => exact ⟨Homeomorph.refl _,fun _ _ _ _ _ _ _ _ _ _ _ ht => ht,fun _ => rfl,fun _ i => Fin.elim0 i⟩
  | succ n =>
    obtain ⟨e,et,ef,el,es⟩ := tracked_move_levels_nonnegative
      (gaps_continuous hg) (gaps_continuous hh) (gaps_monotone mg) (gaps_monotone mh)
      (gaps_coincide he) (gaps_pair mg mh he)
    let d := fiberSubtract (hh 0)
    refine ⟨((fiberSubtract (hg 0)).trans e).trans d.symm,?_,fun p => ef (fiberSubtract (hg 0) p),?_⟩
    · intro D G _ _ _ _ a p t h₁ h₂ ht
      have hu := et D G a p _ (fun i => (h₁ i.succ).sub (h₁ 0))
        (fun i => (h₂ i.succ).sub (h₂ 0)) (ht.sub (h₁ 0))
      refine Eq.mp (congrArg (Known a) ?_) (hu.add (h₂ 0))
      funext y
      exact congrArg (fun z => _ + h 0 z) (ef (fiberSubtract (hg 0) (p y,t y))).symm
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
