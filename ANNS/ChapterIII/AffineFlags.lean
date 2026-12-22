module

public import ANNS.ChapterIII.AffineRay

/-! # Simplices indexed by chains of sign cells -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology Filter ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Walls

variable {A : Walls E J} {x y z : E} {i j : J} {p q : A.Label}

variable {s t : Finset A.Label} {w z : A.Label → ℝ}


def Chain (s : Finset A.Label) : Prop := ∀ p ∈ s, ∀ q ∈ s, p ≤ q ∨ q ≤ p

def value (s : Finset A.Label) (w : A.Label → ℝ) : E :=
  ∑ p ∈ s, w p • center p

def weight (s : Finset A.Label) (w : A.Label → ℝ) (i : J) : ℝ :=
  ∑ p ∈ s, w p * A.test i (center p)

theorem continuous_value (s : Finset A.Label) : Continuous (value s) :=
  continuous_finsetSum _ fun p _ => (continuous_apply p).smul continuous_const

theorem Chain.mono (h : Chain s) (ht : t ⊆ s) : Chain t :=
  fun _ hp _ hq => h _ (ht hp) _ (ht hq)

theorem Chain.top (h : Chain s) (hn : s.Nonempty) : ∃ q ∈ s, ∀ p ∈ s, p ≤ q := by
  obtain ⟨q,hq,hh⟩ := Finset.exists_maximal hn
  exact ⟨q,hq,fun p hp => (h p hp q hq).elim id (hh hp)⟩

theorem value_subset (hs : s ⊆ t) (hw : ∀ a, a ∉ s → w a = 0) :
    value s w = value t w :=
  Finset.sum_subset hs fun p _ hp => by rw [hw p hp,zero_smul]

theorem test_value (hw : w ∈ closedFace s) (i : J) :
    A.test i (value s w) = weight s w i := by
  unfold value weight test
  simp only [map_sum,map_smul,smul_eq_mul,mul_add,Finset.sum_add_distrib,
    ← Finset.sum_mul,hw.2.2,one_mul]

theorem cell_value (hw : w ∈ closedFace s) (hl : ∀ p ∈ s, p ≤ q) :
    value s w ∈ A.cell q := by
  intro i hi
  by_contra hn
  change 0 < A.test i (value s w) at hi
  rw [test_value hw] at hi
  exact hi.not_ge (Finset.sum_nonpos fun p hp => mul_nonpos_of_nonneg_of_nonpos (hw.1 _)
    (outside (smaller (hl p hp) (center_mem p)) hn))

theorem weight_lb (hw : ∀ p ∈ s, 0 < w p) (hq : q ∈ s) (hl : ∀ p ∈ s, p ≤ q)
    (hi : i ∈ q.val) : w q * A.test i (center q) ≤ weight s w i :=
  Finset.single_le_sum (f := fun p => w p * A.test i (center p))
    (fun p hp => mul_nonneg (hw p hp).le (inside (smaller (hl _ hp) (center_mem p)) hi)) hq

theorem active (hw : ∀ p ∈ s, 0 < w p) (hq : q ∈ s) (hl : ∀ p ∈ s, p ≤ q) (i : J) :
    0 < weight s w i ↔ i ∈ q.val := by
  constructor
  · intro he
    by_contra hn
    exact he.not_ge (Finset.sum_nonpos fun p hp =>
      mul_nonpos_of_nonneg_of_nonpos (hw p hp).le (outside (smaller (hl _ hp) (center_mem p)) hn))
  intro hi
  exact (mul_pos (hw _ hq) ((positive_center q).mpr hi)).trans_le (weight_lb hw hq hl hi)

theorem code_value (hw : Carried w s) (hq : q ∈ s) (hl : ∀ p ∈ s, p ≤ q) :
    A.code (value s w) = q := by
  apply Subtype.ext
  ext i
  change 0 < A.test i (value s w) ↔ _
  rw [test_value hw.1]
  exact active hw.2 hq hl i

end Walls
end ANNS.ChapterIII.Triangulations
