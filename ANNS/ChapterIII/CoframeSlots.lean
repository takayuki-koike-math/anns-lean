module

public import ANNS.ChapterIII.LefschetzStar

/-! # ANNS III.2.105. Coordinate creation and contraction in both types -/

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

abbrev hol (j : Fin n) : Fin (n+n) := j.castAdd n
abbrev anti (j : Fin n) : Fin (n+n) := Fin.natAdd n j

abbrev eh (j : Fin n) := create (hol j)
abbrev ea (j : Fin n) := create (anti j)
abbrev ch (j : Fin n) := insertAt (hol j)
abbrev ca (j : Fin n) := insertAt (anti j)

theorem ch_eh (i j : Fin n) (v : Alg n) :
    ch i (eh j v) = (if i = j then v else 0) - eh j (ch i v) := by
  simp only [ch,eh,create_apply,insert_letter,hol,Fin.castAdd_inj]

theorem ca_ea (i j : Fin n) (v : Alg n) :
    ca i (ea j v) = (if i = j then v else 0) - ea j (ca i v) := by
  simp only [ca,ea,create_apply,insert_letter,anti,Fin.natAdd_inj]

theorem ch_ea (i j : Fin n) (v : Alg n) :
    ch i (ea j v) = -ea j (ch i v) := by
  rw [ch,ea,create_apply,insert_letter,ite_eq_right (separated i j),zero_sub]
  rfl

theorem ca_eh (i j : Fin n) (v : Alg n) :
    ca i (eh j v) = -eh j (ca i v) := by
  rw [ca,eh,create_apply,insert_letter,ite_eq_right (separated j i).symm,zero_sub]
  rfl

theorem L_apply (v : Alg n) : L n v = I • ∑ j : Fin n,eh j (ea j v) := by
  rw [L_eq,LinearMap.smul_apply,LinearMap.sum_apply]
  rfl

theorem Λ_apply (v : Alg n) : Λ n v = (-I) • ∑ j : Fin n,ca j (ch j v) := by
  rw [Λ,LinearMap.smul_apply,LinearMap.sum_apply]
  rfl

theorem L_one (n : ℕ) : L n 1 = ppForm singleRow (1 : Mat n) := by
  rw [L,wedgeOp_apply,mul_one]

theorem Λ_one (n : ℕ) : Λ n 1 = 0 := by simp [Λ_apply,ch,insert_one]

end ANNS.ChapterIII.Bidegree.FiberHodge
