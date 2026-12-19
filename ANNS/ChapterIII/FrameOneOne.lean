module

public import ANNS.ChapterIII.FrameStrong

/-! # ANNS III.2.96. Agreement in bidegree (1,1) with the original map of III.1.5 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

open NormalCoordinates

theorem realize_two (i j : Fin n) :
    realize 2 (gen .hol (e i) * gen .anti (e j)) = basic i j := by
  have ht : gen .hol (e i) * gen .anti (e j) =
      ιMulti ℂ 2 ![letter .hol (e i),letter .anti (e j)] := by
    simp [gen,ιMulti_apply]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ht,realize_apply,evaluate_det,Matrix.det_fin_two,basic_apply]
  simp [hol,anti,e,dotProduct,Pi.single_apply,mul_comm]

theorem realize_pair_single (i j : Fin n) :
    realize 2 (pair (singleRow i).row (singleRow j).row) = I • basic i j := by
  rw [singleRow_words,singleRow_words,pair_single,e_conj,map_smul,realize_two]

theorem realize_pp (A : Mat n) :
    realize 2 (ppForm singleRow A) = realize11 (ppForm singleRow A) := by
  simp only [realize11,repr_single]
  simp only [ppForm,map_sum,map_smul,realize_pair_single,smul_smul]

theorem realize_zero (z : ℂ) (v : Fin 0 → H n) :
    realize 0 (z • (1 : Alg n)) v = z := by
  have he : (1 : Alg n) = ιMulti ℂ 0 (fun _ ↦ 0) := by simp
  rw [realize_apply,map_smul,he,evaluate_det,Matrix.det_isEmpty,smul_eq_mul,mul_one]

end ANNS.ChapterIII.Bidegree.Frame
