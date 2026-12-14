module

public import ANNS.ChapterI.EllipticGramWindows
public import ANNS.ChapterI.EllipticGramDiagonal

/-! # The chart with nonzero cutoff contributes a positive definite summand
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : C.SobolevSpace P 0 ≃L[ℂ] H)

variable {K U : Set (Chart n)} {G : P.Index → Chart n → Block r}

theorem gram_parent (h : C.GramFormula P e G) (i : P.Index) :
    C.Contribution P i i (G i) (C.weightWindow P i)
      (fun y ↦ pullBlock 1 (G i y) (diagonalBlock r (C.weightFunction P i y))) := by
  have hp (y) (hy : y ∈ C.weightWindow P i) :=
    positive_scalar_pull (h.positive i y hy.1) (C.weightFunction_ne P i hy)
  refine ⟨pullBlock_smooth (J := fun _ ↦ 1) contDiffOn_const
    (fun a b ↦ (h.smooth i a b).mono inter_subset_left)
    (diagonal_smooth ((C.weightFunction_smooth P i).mono inter_subset_left)),
    fun y hy ↦ (hp y hy).nonneg,fun _ ↦ hp,?_⟩
  intro K hk hK s f hf
  have hz (y) (hy : y ∉ K) : C.localEnergy P (G i) i s f y = 0 := by
    have he : C.localVector P f i y = 0 := by
      by_cases ht : y ∈ (C.chart (P.chart i)).target
      · rw [C.localVector_eq P _ _ ht]
        have hh : C.coordinateValue f (P.chart i) y = 0 := funext fun a ↦
          C.coordinate_inChart (P.chart i) hf a y hy (hk.trans inter_subset_left)
        rw [hh,smul_zero]
      funext a
      exact indicator_of_notMem ht _
    rw [localEnergy,he,gramPair_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply setIntegral_congr_fun hK.measurableSet
  intro y hy
  dsimp only
  rw [localEnergy,gramPair_pullBlock,one_smul,diagonal_apply,diagonal_apply,
    C.localVector_eq P s i (hk hy).1,C.localVector_eq P f i (hk hy).1]

end ANNS.SmoothBundle.CoordinateCover
