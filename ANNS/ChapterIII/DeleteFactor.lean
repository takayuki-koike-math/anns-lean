module

public import ANNS.ChapterIII.CoframeSlots

/-! # ANNS III.2.105. Deleting one factor of an indexed wedge without reordering the other factors -/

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

def letters (s : Side) (a : Fin p → Fin n) : Alg n := word s (e ∘ a)

theorem letters_nil (s : Side) (a : Fin 0 → Fin n) : letters s a = 1 := word_zero ..

theorem letters_cons (s : Side) (i : Fin n) (a : Fin p → Fin n) :
    letters s (Fin.cons i a) = basisGen s i * letters s a := by
  rw [letters,show e ∘ Fin.cons i a = Fin.cons (e i) (e ∘ a) from by
    funext r; cases r using Fin.cases <;> simp,word_succ]
  rfl

def deleted (s : Side) : {p : ℕ} → (Fin p → Fin n) → Fin p → Alg n
  | 0, _, r => r.elim0
  | _+1, a, r => letters s (a ∘ r.succAbove)

theorem deleted_zero (s : Side) (i : Fin n) (a : Fin p → Fin n) :
    deleted s (Fin.cons i a) 0 = letters s a := by
  rw [deleted]
  congr 1

theorem deleted_succ (s : Side) (i : Fin n) (a : Fin p → Fin n) (r : Fin p) :
    deleted s (Fin.cons i a) r.succ = basisGen s i * deleted s a r := by
  cases p with
  | zero => exact r.elim0
  | succ p =>
    rw [deleted,Fin.cons_comp_succ_succAbove,letters_cons,deleted]
    rfl

theorem eh_mul (i : Fin n) (v : Alg n) : eh i v = basisGen .hol i * v := by
  rw [eh,create_apply,hol,covector_hol]

theorem ea_mul (i : Fin n) (v : Alg n) : ea i v = basisGen .anti i * v := by
  rw [ea,create_apply,anti,covector_anti]

theorem indexed (J : Positivity.Index p n) (K : Positivity.Index q n) :
    monomial J K = letters .hol J * letters .anti K := by
  have he : ∀ {k : ℕ} (R : Positivity.Index k n),
      (Positivity.selector R).row = e ∘ R := by
    intro k R
    funext i
    rw [selector_row,Pi.basisFun_apply]
    rfl
  rw [monomial,he,he,letters,letters]

end ANNS.ChapterIII.Bidegree.FiberHodge
