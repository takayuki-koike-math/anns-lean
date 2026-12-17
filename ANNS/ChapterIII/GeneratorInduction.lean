module

public import ANNS.ChapterIII.CovectorPull
public import ANNS.ChapterIII.HolomorphicJacobian

/-! # ANNS III.1, p.373. Coordinate induction and the two Jacobian blocks -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 610000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ExteriorAlgebra ComplexTangent Matrix Positivity
open scoped Matrix ComplexOrder
open scoped TensorProduct

variable {n p q : ℕ}

open OneOne
variable {m k : ℕ}

theorem gen_sum (s : Side) (u : H n) : gen s u = ∑ i, u i • basisGen s i := by
  conv_lhs => rw [← NormalCoordinates.coordinates_sum u]
  simp only [gen,map_sum,map_smul,basisGen,OneOne.e]

theorem basis_induction (P : Alg n → Prop) (ho : P 1)
    (ha : ∀ v w, P v → P w → P (v+w)) (hs : ∀ (c : ℂ) v, P v → P (c • v))
    (hb : ∀ s (i : Fin n) v, P v → P (basisGen s i * v)) (v : Alg n) : P v := by
  have hz : P 0 := by simpa using hs 0 _ ho
  have hg (s : Side) (u : H n) (a : Alg n) (hp : P a) : P (gen s u * a) := by
    rw [gen_sum,Finset.sum_mul]
    apply Finset.sum_induction
    · exact ha
    · exact hz
    · intro i _
      rw [smul_mul_assoc]
      exact hs _ _ (hb s i a hp)
  have mul (u : Alg n) : ∀ a, P a → P (u * a) := by
    induction u using ExteriorAlgebra.induction with
    | algebraMap c =>
      intro a hp
      rw [← Algebra.smul_def]
      exact hs c a hp
    | ι z =>
      intro a hp
      rw [split_letter z,map_add,add_mul]
      exact ha _ _ (hg .hol _ a hp) (hg .anti _ a hp)
    | mul x y hx hy =>
      intro a hp
      rw [mul_assoc]
      exact hx _ (hy _ hp)
    | add x y hx hy =>
      intro a hp
      rw [add_mul]
      exact ha _ _ (hx _ hp) (hy _ hp)
  simpa using mul v 1 ho

def block (J : Matrix (Fin m) (Fin n) ℂ) : Side → Fin m → H n
  | .hol => J.row
  | .anti => fun i ↦ conj (J.row i)

theorem block_basis (J : Matrix (Fin m) (Fin n) ℂ) (s : Side) (i : Fin m) :
    back J (basisGen s i) = gen s (block J s i) := by
  change back J (gen s (e i)) = _
  cases s with
  | hol => rw [back_hol,e,single_one_vecMul]; rfl
  | anti =>
    have h := back_anti J (e i)
    rw [e_conj,e,single_one_vecMul] at h
    exact h

theorem back_basis (J : Matrix (Fin m) (Fin n) ℂ) (s : Side) (i : Fin m) :
    back J (basisGen s i) = ∑ j, block J s i j • basisGen s j := by
  rw [block_basis,gen_sum]

end ANNS.ChapterIII.Bidegree
