module

public import ANNS.ChapterIII.HighestDegreeSlots

/-! # ANNS III.2.110. Transport of the Lefschetz adjoint through the density pairing -/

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

set_option maxRecDepth 4096

/-- Adjoint of the *new* Lefschetz operator for the *reference* metric. -/
def referenceLower (γ : Fin n → ℝ) (v : Alg n) : Alg n :=
  ∑ i,(γ i : ℂ) • ((-I) • ca i (ch i v))

theorem reference_adjoint (γ : Fin n → ℝ) (v w : Alg n) :
    gram (referenceLower γ v) w = gram v (wedgeOp (diag γ) w) := by
  rw [referenceLower,gram_sum,wedgeOp_apply,omega_diag,gram_sum']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : gram (ca i (ch i v)) w = gram v (eh i (ea i w)) :=
    ((adjoint_create (hol i)).mul (adjoint_create (anti i))).symm v w
  rw [gram_smul,gram_smul,gram_smul',gram_smul',he,conj_ofReal,conj_I]

theorem lower_dual (h : ∀ i,0 < γ i) (v : Alg n) :
    lower (diag γ) (dualMap (diag γ) v) = dualMap (diag γ) (referenceLower γ v) := by
  have hg := diag_posDef h
  apply metricGram_ext hg
  intro z
  apply mul_left_cancel₀ hg.det_pos.ne'
  rw [lower_adjoint hg,dual_gram hg,dual_gram hg,reference_adjoint]

theorem eh_reference_top (γ : Fin n → ℝ) (i : Fin n) (hv : ofType n q v) :
    eh i (referenceLower γ v) = (γ i : ℂ) • (I • ca i v) := by
  have he (j : Fin n) : eh i (ca j (ch j v)) = -(if j = i then ca j v else 0) := by
    have hz := ch_eh j i v
    rw [eh_top i hv,map_zero,eq_comm,sub_eq_zero] at hz
    rw [← neg_eq_iff_eq_neg,← ca_eh,← hz,apply_ite (ca j),map_zero]
  rw [referenceLower,map_sum,Finset.sum_eq_single i]
  · rw [map_smul,map_smul,he,ite_eq_left rfl,neg_smul,smul_neg I,neg_neg]
  · intro j _ hj
    rw [map_smul,map_smul,he,ite_eq_right hj,neg_zero,smul_zero,smul_zero]
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

end ANNS.ChapterIII.Bidegree.FiberHodge
