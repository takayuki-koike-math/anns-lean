module

public import ANNS.ChapterIII.BumpConnected

/-! # ANNS III.2.158. The intermediate domains and formula (205) with finite indices -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1430000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}
variable {V Q : Opens X} {w : X → ℝ} {ι : Type} {P : ι → Site A}
variable {D₀ : (X → ℝ) → Prop}
variable {a : Coordinate A} {s : Site A} {K : Set X}

/-- Explicit indexing as in (205). We number the ball used in passing
    from Ω j to Ω (j+1) by j, starting with j=0. -/
structure Stages (P : ι → Site A) (D₀ : (X → ℝ) → Prop) (U V : Opens X)
    (N : ℕ) (Ω B : ℕ → Opens X) : Prop where
  first : Ω 0 = U
  last : Ω N = V
  stage : ∀ j ≤ N, ∃ v, ChainOf P D₀ U v (Ω j)
  step : ∀ j < N, (∃ i, B j = (P i).dom) ∧
    Ω (j+1) = Ω j ⊔ (Ω (j+1) ⊓ B j) ∧
    SteinOpen A (Ω j ⊓ B j) ∧ SteinOpen A (Ω (j+1) ⊓ B j)

theorem ChainOf.stages (h : ChainOf P D₀ U v V) :
    ∃ (N : ℕ) (Ω B : ℕ → Opens X), Stages P D₀ U V N Ω B := by
  induction h with
  | start k d =>
    exact ⟨0,fun _ => U,fun _ => ⊥,rfl,rfl,fun _ _ => ⟨_,.start k d⟩,by simp⟩
  | @step w Q a i t ht g e ih =>
    obtain ⟨N,Ω,B,l⟩ := ih
    let T := (P i).enlarge Q (g i)
    let Ω' := Function.update Ω (N+1) T
    let B' := Function.update B N (P i).dom
    have k (j : ℕ) (hj : j ≤ N) : Ω' j = Ω j :=
      Function.update_of_ne (by omega) _ _
    have r : Ω' (N+1) = T := Function.update_self _ _ _
    refine ⟨N+1,Ω',B',(k 0 (Nat.zero_le _)).trans l.first,r,?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le hj with u|u
      · rw [u,r]
        exact ⟨_,.step a i t ht g e⟩
      rw [k _ (by omega)]
      exact l.stage _ (by omega)
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with u|u
    · subst j
      rw [r,k _ le_rfl,l.last,show B' N = (P i).dom from Function.update_self _ _ _]
      exact ⟨⟨i,rfl⟩,(P i).formula Q (g i),(P i).stein (a.valid.good i) (a.valid.desc i),
        (P i).stein (g i) ((a.valid.enlarge i ht.le g).desc i)⟩
    rw [k _ u.le,k _ (by omega),show B' j = B j from Function.update_of_ne u.ne _ _]
    exact l.step j u

namespace Stages
variable {N : ℕ} {Ω B : ℕ → Opens X} (l : Stages P D₀ U V N Ω B)

include l

theorem covered (i : closure (U : Set X) ⊆ V) (x : X) (hx : x ∈ frontier (U : Set X)) :
    ∃ j < N, x ∈ B j := by
  have n : x ∉ Ω 0 := by rw [l.first]; exact fun h => hx.2 (by rwa [U.isOpen.interior_eq])
  have r : ∀ k ≤ N, x ∈ Ω k → ∃ j < N, x ∈ B j := by
    intro k hk
    induction k with
    | zero => exact fun h => (n h).elim
    | succ k ih =>
      intro e
      rw [(l.step k hk).2.1] at e
      rcases e with e|e
      · exact ih (by omega) e
      exact ⟨k,hk,e.2⟩
  exact r N le_rfl (by rw [l.last]; exact i hx.1)

theorem single (j : ℕ) (hj : j < N) : Bumped A (Ω j) (Ω (j+1)) :=
  Bumped.step (l.step _ hj).2.1 (l.step _ hj).2.2.2 (l.step _ hj).2.2.1

end Stages

end ANNS.ChapterIII.Bumping.Support

