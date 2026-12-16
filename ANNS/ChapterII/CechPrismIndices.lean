module

public import ANNS.ChapterII.CechRefinement

/-! # ANNS II.3.76. The ordered prism of two refinement maps, with repeated indices -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

variable {U : ι → Opens X} {V : κ → Opens X} {W : τ → Opens X}

variable (r s : Refinement U V)

def mix {n : ℕ} (j : Fin (n+1)) (t : Fin (n+1) → κ) : Fin (n+2) → ι :=
  fun k ↦ if j.castSucc < k then s.index (t (j.predAbove k)) else r.index (t (j.predAbove k))

theorem mix_le {n : ℕ} (j : Fin (n+1)) (t : Fin (n+1) → κ) :
    meet V t ≤ meet U (mix r s j t) := by
  intro x hx k
  unfold mix
  split
  · exact s.le _ (hx _)
  · exact r.le _ (hx _)

set_option maxHeartbeats 3000000

local macro "compare_vertices" : tactic => `(tactic| (
  split_ifs
  all_goals grind [Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_zero, Fin.coe_castPred]))

theorem mix_start (n : ℕ)
    (t : Fin (n+1) → κ) :
    mix r s 0 t ∘ (0 : Fin (n+2)).succAbove = s.index ∘ t := by
  funext k
  simp only [mix,Function.comp_apply,Fin.succAbove,Fin.predAbove]
  compare_vertices

theorem mix_finish (n : ℕ)
    (t : Fin (n+1) → κ) :
    mix r s (Fin.last n) t ∘ (Fin.last (n+1)).succAbove = r.index ∘ t := by
  funext k
  simp only [mix,Function.comp_apply,Fin.succAbove,Fin.predAbove]
  compare_vertices

theorem mix_early {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) (h : i ≤ j.castSucc)
    (t : Fin (n+2) → κ) :
    mix r s j.succ t ∘ i.castSucc.succAbove = mix r s j (t ∘ i.succAbove) := by
  funext k
  simp only [mix,Function.comp_apply,Fin.succAbove,Fin.predAbove]
  compare_vertices

theorem mix_middle {n : ℕ} (j : Fin (n+1))
    (t : Fin (n+2) → κ) :
    mix r s j.succ t ∘ j.castSucc.succ.succAbove = mix r s j.castSucc t ∘ j.castSucc.succ.succAbove := by
  funext k
  simp only [mix,Function.comp_apply,Fin.succAbove,Fin.predAbove]
  compare_vertices

theorem mix_late {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) (h : j.castSucc < i)
    (t : Fin (n+2) → κ) :
    mix r s j.castSucc t ∘ i.succ.succAbove = mix r s j (t ∘ i.succAbove) := by
  funext k
  simp only [mix,Function.comp_apply,Fin.succAbove,Fin.predAbove]
  compare_vertices

theorem mix_repeat_early {n : ℕ} (i j : Fin (n+1)) (h : i ≤ j)
    (t : Fin (n+1) → κ) :
    mix r s j t ∘ i.castSucc.predAbove = mix r s j.succ (t ∘ i.predAbove) := by
  funext k
  simp only [mix,Function.comp_apply,Fin.predAbove]
  compare_vertices

theorem mix_repeat_late {n : ℕ} (i j : Fin (n+1)) (h : j ≤ i)
    (t : Fin (n+1) → κ) :
    mix r s j t ∘ i.succ.predAbove = mix r s j.castSucc (t ∘ i.predAbove) := by
  funext k
  simp only [mix,Function.comp_apply,Fin.predAbove]
  compare_vertices

end OrderedCech

end ANNS.ChapterII
