module

public import ANNS.ChapterIII.ExteriorPull
public import ANNS.ChapterIII.RealBidegree
public import ANNS.ChapterIII.BarDerivative

/-! # ANNS III.1, p.373. The graded pullback, functoriality and complex conjugation -/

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

abbrev back (J : Matrix (Fin n) (Fin m) ℂ) : Alg n →ₐ[ℂ] Alg m :=
  ExteriorAlgebra.map (cotangent J)

theorem back_hol (J : Matrix (Fin n) (Fin m) ℂ) (v : H n) :
    back J (gen .hol v) = gen .hol (v ᵥ* J) := by
  simp only [gen,back,map_apply_ι,cotangent_hol]

theorem back_anti (J : Matrix (Fin n) (Fin m) ℂ) (v : H n) :
    back J (gen .anti (conj v)) = gen .anti (conj (v ᵥ* J)) := by
  simp only [gen,back,map_apply_ι,cotangent_anti]

theorem split_letter (x : Letters n) :
    x = letter .hol (splitHol n x) + letter .anti (splitAnti n x) := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;>
    simp only [letter,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left,Fin.append_right,
      Pi.add_apply,Pi.zero_apply,add_zero,zero_add,splitHol,splitAnti]

theorem back_one (v : Alg n) : back (1 : Mat n) v = v := by
  induction v using ExteriorAlgebra.induction with
  | algebraMap z => exact AlgHom.commutes _ _
  | ι v =>
    rw [split_letter v,map_add,map_add]
    have he := back_anti (1 : Mat n) (conj (splitAnti n v))
    simpa only [vecMul_one,starRingEnd_self_apply,gen] using
      congrArg₂ (· + ·) (back_hol (1 : Mat n) (splitHol n v)) he
  | mul x y hx hy => rw [map_mul,hx,hy]
  | add x y hx hy => rw [map_add,hx,hy]

theorem back_mul (J : Matrix (Fin n) (Fin m) ℂ) (K : Matrix (Fin m) (Fin k) ℂ) (v : Alg n) :
    back K (back J v) = back (J * K) v := by
  induction v using ExteriorAlgebra.induction with
  | algebraMap z => simp
  | ι v =>
    have hh (u : H n) : back K (back J (gen .hol u)) = back (J*K) (gen .hol u) := by
      rw [back_hol,back_hol,back_hol,vecMul_vecMul]
    have ha (u : H n) :
        back K (back J (gen .anti (conj u))) = back (J*K) (gen .anti (conj u)) := by
      rw [back_anti,back_anti,back_anti,vecMul_vecMul]
    rw [split_letter v,map_add,map_add,map_add,map_add]
    simpa only [starRingEnd_self_apply,gen] using
      congrArg₂ (· + ·) (hh (splitHol n v)) (ha (conj (splitAnti n v)))
  | mul x y hx hy => rw [map_mul,map_mul,map_mul,hx,hy]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

theorem back_bar (J : Matrix (Fin n) (Fin m) ℂ) (v : Alg n) :
    back J (barAlg n v) = barAlg m (back J v) := by
  induction v using ExteriorAlgebra.induction with
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one,barAlg_smul,map_smul,map_smul,barAlg_smul]
    simp
  | ι v =>
    have hh (u : H n) : back J (barAlg n (gen .hol u)) = barAlg m (back J (gen .hol u)) := by
      have he (w : H n) : barAlg n (gen .hol w) = gen .anti (conj w) := by
        rw [gen,barAlg_ι,exchange_hol]; rfl
      rw [back_hol,he,back_anti,gen,gen,barAlg_ι,exchange_hol]
    have ha (u : H n) : back J (barAlg n (gen .anti (conj u))) =
        barAlg m (back J (gen .anti (conj u))) := by
      rw [back_anti]
      simp only [gen,barAlg_ι,exchange_anti,starRingEnd_self_apply]
      exact back_hol J u
    rw [split_letter v,map_add,map_add,map_add,map_add,map_add]
    simpa only [starRingEnd_self_apply,gen] using
      congrArg₂ (· + ·) (hh (splitHol n v)) (ha (conj (splitAnti n v)))
  | mul x y hx hy => rw [map_mul,map_mul,map_mul,map_mul,hx,hy]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

end ANNS.ChapterIII.Bidegree
