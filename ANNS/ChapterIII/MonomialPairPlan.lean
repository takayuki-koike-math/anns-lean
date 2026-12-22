module

public import ANNS.ChapterIII.MonomialPairCount

/-! # ANNS III.2.71–72. A finite comparison strategy for two monomials -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1020000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

open Set
open scoped Classical
set_option maxRecDepth 5000
variable {ι σ : Type} {E : Faces ι} {u v : ι → ℕ} {i j : ι}
variable {F : Faces (Option ι)} {C : Finset ι} {k l : ι} {N : ℕ}

/-- A strategy valid for every incidence pattern permitted after a step.
It branches on the incidence pattern of the strict transforms. -/
inductive PairPlan : {ι : Type} → Faces ι → (ι → ℕ) → (ι → ℕ) → Prop
  | finish {ι : Type} {E : Faces ι} {u v : ι → ℕ} (h : Ordered E u v) : PairPlan E u v
  | split {ι : Type} {E : Faces ι} {u v : ι → ℕ} (i j : ι) (h : Cross E u v i j)
      (next : ∀ F, Refines E {i,j} F → PairPlan F (raise {i,j} u) (raise {i,j} v)) :
      PairPlan E u v

theorem bounded_plan (N : ℕ) : ∀ {ι : Type} [Finite ι] {E : Faces ι} {u v : ι → ℕ},
    Bounds E u v N → PairPlan E u v := by
  induction N with
  | zero =>
    intro ι _ E u v hn
    exact .finish (ordered_iff.mpr fun i j h => h.pos.not_ge (hn i j h))
  | succ N ih =>
    suffices ∀ b : ℕ, ∀ {ι : Type} [Finite ι] {E : Faces ι} {u v : ι → ℕ},
        Bounds E u v (N+1) → (peaks E u v (N+1)).ncard = b → PairPlan E u v by
      intro ι _ E u v hn
      exact this _ hn rfl
    intro b
    induction b using Nat.strong_induction_on with
    | ind b hb =>
      intro ι _ E u v hn he
      by_cases ht : Bounds E u v N
      · exact ih ht
      unfold Bounds at ht
      push Not at ht
      obtain ⟨i,j,h,hs⟩ := ht
      apply PairPlan.split i j h
      intro F hf
      exact hb _ (by rw [← he]; exact hn.drop h hs hf) (hn.keep h hf) rfl

theorem pair_plan [Finite ι] (E : Faces ι) (u v : ι → ℕ) : PairPlan E u v := by
  obtain ⟨N,hN⟩ := bound E u v
  exact bounded_plan N hN

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
