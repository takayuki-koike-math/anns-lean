module

public import ANNS.ChapterI.EllipticGramBlocks

/-! # Smooth local products and strict positivity of a sum of pulled-back terms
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


variable {U : Set (Chart n)} {D T : Chart n → Block r} {J : Chart n → ℝ}

theorem pullBlock_smooth (hJ : ContDiffOn ℝ ∞ J U)
    (hd : ∀ a b,ContDiffOn ℝ ∞ (fun y ↦ D y a b) U)
    (ht : ∀ a b,ContDiffOn ℝ ∞ (fun y ↦ T y a b) U) (a b : Fin r) :
    ContDiffOn ℝ ∞ (fun y ↦ pullBlock (J y) (D y) (T y) a b) U := by
  apply (Complex.ofRealCLM.contDiff.comp_contDiffOn hJ).mul
  apply ContDiffOn.sum
  intro c _
  apply (Complex.conjCLE.contDiff.comp_contDiffOn (ht c a)).mul
  exact ContDiffOn.sum (fun d _ ↦ (hd c d).mul (ht d b))

theorem gramPair_smooth (hd : ∀ a b,ContDiffOn ℝ ∞ (fun y ↦ D y a b) U)
    {v w : Chart n → Fiber r} (hv : ∀ a,ContDiffOn ℝ ∞ (fun y ↦ v y a) U)
    (hw : ∀ a,ContDiffOn ℝ ∞ (fun y ↦ w y a) U) :
    ContDiffOn ℝ ∞ (fun y ↦ gramPair (D y) (v y) (w y)) U := by
  simp only [gramPair,packMatrix_apply]
  apply ContDiffOn.sum
  intro a _
  apply ContDiffOn.mul _ (hw a)
  exact Complex.conjCLE.contDiff.comp_contDiffOn
    (ContDiffOn.sum fun b _ ↦ (hd a b).mul (hv b))

theorem positive_sum {ι : Type*} [Fintype ι] {G : ι → Block r} (i : ι)
    (hp : PositiveBlock (G i)) (hn : ∀ j v,0 ≤ (gramPair (G j) v v).re) :
    PositiveBlock (∑ j,G j) := by
  intro v hv
  rw [gramPair_sum,Complex.re_sum]
  exact Finset.sum_pos' (fun j _ ↦ hn j v) ⟨i,Finset.mem_univ _,hp v hv⟩

theorem pullBlock_nonneg {J : ℝ} {D T : Block r} (hj : 0 ≤ J)
    (hd : PositiveBlock D) (v : Fiber r) :
    0 ≤ (gramPair (pullBlock J D T) v v).re := by
  rw [gramPair_pullBlock,Complex.real_smul,Complex.re_ofReal_mul]
  exact mul_nonneg hj (hd.nonneg _)

end ANNS.EllipticLocal
