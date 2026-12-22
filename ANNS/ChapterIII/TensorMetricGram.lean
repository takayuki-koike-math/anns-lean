module

public import ANNS.ChapterIII.MetricLefschetz

/-! # ANNS III.2.105. Hermitian product on all bidegrees tensored with the bundle fiber -/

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

abbrev Coeff (n r : ℕ) := Fin r → Alg n

def fiber (A : Mat n) (M : Mat r) (v w : Coeff n r) : ℂ :=
  ∑ j,∑ i,M i j * metricGram A (v j) (w i)

def coordinates (B : Mat n) (v : Coeff n r) (S : Idx n) : H r :=
  fun i ↦ (exteriorBasis n).repr (back B (v i)) S

variable {M N : Mat r} {A B : Mat n} {f h : Coeff n r}

theorem fiber_expand (e : pull A B = 1) (M : Mat r) (v w : Coeff n r) :
    fiber A M v w =
      ∑ S, star (coordinates B w S) ⬝ᵥ M *ᵥ coordinates B v S := by
  simp only [fiber,normal_gram e,gram,coordinates,Matrix.mulVec,dotProduct,Pi.star_apply,
    star_def,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem coordinates_ne (hb : IsUnit B) (hf : f ≠ 0) : ∃ S,coordinates B f S ≠ 0 := by
  by_contra! h
  apply hf
  funext j
  apply back_injective hb
  apply (exteriorBasis n).repr.injective
  ext S : 1
  rw [show (0 : Coeff n r) j = 0 from rfl,map_zero,map_zero,Finsupp.zero_apply]
  exact congrFun (h S) j

theorem fiber_nonneg (ha : A.PosDef) (hm : M.PosDef) (v : Coeff n r) :
    0 ≤ fiber A M v v := by
  obtain ⟨B,_,e⟩ := formula_97 ha
  rw [fiber_expand e]
  exact Finset.sum_nonneg fun _ _ ↦ hm.posSemidef.dotProduct_mulVec_nonneg _

theorem fiber_pos (ha : A.PosDef) (hm : M.PosDef) (hf : f ≠ 0) :
    0 < fiber A M f f := by
  obtain ⟨B,hb,e⟩ := formula_97 ha
  obtain ⟨S,hs⟩ := coordinates_ne hb hf
  rw [fiber_expand e]
  exact Finset.sum_pos' (fun _ _ ↦ hm.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨S,Finset.mem_univ _,hm.dotProduct_mulVec_pos hs⟩

end ANNS.ChapterIII.Bidegree.FiberHodge
