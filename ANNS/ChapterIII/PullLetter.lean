module

public import ANNS.ChapterIII.CoframeSlots

/-! # ANNS III.2.105. The two conjugate blocks of a pullback in a unitary coframe -/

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

theorem letter_induction (P : Alg n → Prop) (ho : P 1)
    (ha : ∀ v w,P v → P w → P (v+w)) (hs : ∀ (c : ℂ) v,P v → P (c • v))
    (hb : ∀ i : Fin (n+n),∀ v,P v → P (covector i * v)) (v : Alg n) : P v := by
  refine basis_induction P ho ha hs ?_ v
  intro s i w hw
  cases s with
  | hol => rw [← covector_hol]; exact hb _ _ hw
  | anti => rw [← covector_anti]; exact hb _ _ hw

def block (M : Mat n) (i j : Fin (n+n)) : ℂ :=
  cotangent M (e i) j

theorem block_hol (M : Mat n) (i : Fin n) :
    cotangent M (e (i.castAdd n)) = Fin.append (M.row i) 0 := by
  have h : e (i.castAdd n) = letter .hol (e i) := by
    change OneOne.e _ = Fin.append (OneOne.e i) 0
    funext j
    refine Fin.addCases (m := n) (n := n) ?_ ?_ j <;> intro a
    · simp [OneOne.e,Pi.single_apply]
    · simp only [OneOne.e,Pi.single_apply,Fin.append_right,Pi.zero_apply,ite_eq_right (separated i a).symm]
  rw [h,cotangent_hol,e,single_one_vecMul]
  rfl

theorem block_anti (M : Mat n) (i : Fin n) :
    cotangent M (e (Fin.natAdd n i)) = Fin.append 0 (conj (M.row i)) := by
  have h : e (Fin.natAdd n i) = letter .anti (conj (e i)) := by
    rw [e_conj]
    change OneOne.e _ = Fin.append 0 (OneOne.e i)
    funext j
    refine Fin.addCases (m := n) (n := n) ?_ ?_ j <;> intro a
    · simp only [OneOne.e,Pi.single_apply,Fin.append_left,Pi.zero_apply,ite_eq_right (separated a i)]
    · rw [Fin.append_right]; simp [OneOne.e,Pi.single_apply]
  rw [h,cotangent_anti,e,single_one_vecMul]
  rfl

theorem block_adjoint (M : Mat n) (i j : Fin (n+n)) :
    block M i j = conj (block Mᴴ j i) := by
  refine Fin.addCases (m := n) (n := n) ?_ ?_ i <;>
    intro r <;> refine Fin.addCases (m := n) (n := n) ?_ ?_ j <;> intro s
  all_goals simp only [block,block_hol,block_anti,Fin.append_left,Fin.append_right]
  all_goals simp [Matrix.row]

theorem back_letter (M : Mat n) (i : Fin (n+n)) :
    back M (covector i) = ∑ j,block M i j • covector j := by
  simp only [back,covector,ExteriorAlgebra.map_apply_ι,block,← map_smul,← map_sum,
    NormalCoordinates.coordinates_sum]

end ANNS.ChapterIII.Bidegree.FiberHodge
