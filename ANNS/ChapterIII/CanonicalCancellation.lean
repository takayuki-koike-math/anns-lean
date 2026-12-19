module

public import ANNS.ChapterIII.CanonicalBlade

/-! # ANNS III.2.(182). Cancellation of the volume factor against the canonical component -/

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

theorem canonical_pull (B : Mat n) :
    back B (dzStar n) = B.det • dzStar n := by
  rw [dzStar,back_word,← word_det]
  congr 1
  funext i
  change (Pi.basisFun ℂ (Fin n) i) ᵥ* B = B.row i
  rw [Pi.basisFun_apply,single_one_vecMul]

theorem top_pull (B : Mat n) (hv : ofType n 0 v) :
    back B v = B.det • v := by
  obtain ⟨a,rfl⟩ := top_scalar hv
  rw [map_smul,canonical_pull,smul_comm]

theorem canonical_cancel {A : Mat n} (ha : A.PosDef) (hv : ofType n 0 v) (w : Alg n) :
    A.det * metricGram A v w = gram v w := by
  rw [metricGram,top_pull _ hv,Matrix.det_nonsing_inv,det_transpose,Ring.inverse_eq_inv,gram_smul,
    mul_inv_cancel_left₀ ha.det_pos.ne']

theorem canonical_volume (hv : ofType n 0 v) (hw : ofType n 0 w) :
    Complex.I ^ (n*n) • (v * barAlg n w) = gram v w • volume n := by
  obtain ⟨a,rfl⟩ := top_scalar hv
  obtain ⟨c,rfl⟩ := top_scalar hw
  rw [barAlg_smul,smul_mul_assoc,mul_smul_comm,smul_comm,smul_comm (I ^ _),
    canonical_pair,gram_smul,gram_smul',canonical_norm,mul_one,mul_smul]

theorem canonical_star (n : ℕ) :
    hodge n (dzStar n) = Complex.I ^ (n*n) • dzStar n := by
  have ht := hodge_type (canonical_type n)
  rw [Nat.sub_zero,Nat.sub_self] at ht
  obtain ⟨c,hc⟩ := top_scalar ht
  have he := star_wedge (canonical_type n) (canonical_type n)
  rw [hc,canonical_norm,one_smul,smul_mul_assoc,← canonical_pair] at he
  have hn : dzStar n * barAlg n (dzStar n) ≠ 0 := fun h ↦
    volume_ne_zero n (by rw [← canonical_pair,h,smul_zero])
  rw [hc,smul_left_injective ℂ hn he]

theorem canonical_metric_star {A : Mat n} (ha : A.PosDef) (hv : ofType n 0 v) :
    metricHodge A v = Complex.I ^ (n*n) • v := by
  rw [metricHodge_apply,top_pull _ hv,Matrix.det_nonsing_inv,det_transpose,Ring.inverse_eq_inv,map_smul,
    smul_inv_smul₀ ha.det_pos.ne']
  obtain ⟨c,rfl⟩ := top_scalar hv
  rw [map_smul,canonical_star,smul_comm]

end ANNS.ChapterIII.Bidegree.FiberHodge
