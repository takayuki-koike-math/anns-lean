module

public import ANNS.ChapterI.EllipticGramSmooth

/-! # Scalar frame factors, including the native Sobolev metric
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}


def diagonalBlock (r : ℕ) (c : ℂ) : Block r := fun i j ↦ if i = j then c else 0

theorem diagonal_apply (c : ℂ) (v : Fiber r) :
    packMatrix r (diagonalBlock r c) v = c • v := by
  funext a
  simp [packMatrix_apply,diagonalBlock,ite_mul]

theorem diagonal_smooth {U : Set (Chart n)} {c : Chart n → ℂ}
    (h : ContDiffOn ℝ ∞ c U) (a b : Fin r) :
    ContDiffOn ℝ ∞ (fun y ↦ diagonalBlock r (c y) a b) U := by
  by_cases he : a = b
  · simpa only [diagonalBlock,ite_eq_left he] using h
  simp only [diagonalBlock,ite_eq_right he]
  exact contDiffOn_const

theorem gramPair_one (v w : Fiber r) :
    gramPair (diagonalBlock r 1) v w = ∑ a,conj (v a) * w a := by
  simp only [gramPair,diagonal_apply,one_smul]

theorem positive_identity (r : ℕ) : PositiveBlock (diagonalBlock r 1) := by
  intro v hv
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hv
  change v a ≠ 0 at ha
  rw [gramPair_one,Complex.re_sum]
  simp only [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨a,Finset.mem_univ _,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha)⟩

theorem positive_scalar_pull {D : Block r} (h : PositiveBlock D) {c : ℂ} (hc : c ≠ 0) :
    PositiveBlock (pullBlock 1 D (diagonalBlock r c)) := by
  intro v hv
  rw [gramPair_pullBlock,one_smul,diagonal_apply]
  exact h _ (smul_ne_zero hc hv)

end ANNS.EllipticLocal
