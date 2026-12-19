module

public import ANNS.ChapterIII.DiagonalNakano

/-! # ANNS III.2.109. The least sum in degree q and its strict positivity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open Matrix

open WithFrame.Connection Positivity

set_option backward.defeqAttrib.useBackward true

variable {G R B : Mat n} {γ : Fin n → ℝ}

def firstSum (γ : Fin n → ℝ) (e : q ≤ n) : ℝ := ∑ i : Fin q,γ (i.castLE e)

def headIndex (e : q ≤ n) : Index q n := OrderEmbedding.ofStrictMono (Fin.castLE e) (Fin.strictMono_castLE e)

theorem head_selected (γ : Fin n → ℝ) (e : q ≤ n) :
    selected γ (headIndex e) = firstSum γ e := rfl

theorem index_le (K : Index q n) (i : Fin q) : i.val ≤ (K i).val := by
  obtain ⟨i,h⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have u : i < q := Nat.lt_of_succ_lt h
    have v : (K ⟨i,u⟩).val < (K ⟨i+1,h⟩).val :=
      K.strictMono (show (⟨i,u⟩ : Fin q) < ⟨i+1,h⟩ from Nat.lt_succ_self _)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih u) v)

theorem firstSum_le (e : q ≤ n) (h : Monotone γ) (K : Index q n) :
    firstSum γ e ≤ selected γ K :=
  Finset.sum_le_sum fun i _ ↦ h (show i.castLE e ≤ K i from index_le K i)

theorem firstSum_pos (e : q ≤ n) (hq : 0 < q) (h : ∀ i,0 < γ i) :
    0 < firstSum γ e := by
  have : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  exact Finset.sum_pos (fun _ _ ↦ h _) Finset.univ_nonempty

end ANNS.ChapterIII.Bidegree.FiberHodge
