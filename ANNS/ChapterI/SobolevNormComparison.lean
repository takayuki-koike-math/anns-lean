module

public import ANNS.ChapterI.SobolevOverlapCoordinates
public import ANNS.ChapterI.CompactMatrixSobolevBounds
public import ANNS.ChapterI.SobolevOrderMaps

/-! # I.8.23: comparison of the actual Sobolev norms

Both coordinate covers, bundle trivializations and square partitions may
change. Constants are derived from the actual transition maps, their compact
overlap carriers and the proved matrix L² estimates.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover
open SmoothFields SmoothPartials

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C D : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (Q : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (D.chart j).source))

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem sobolev_sourceJetSum_le (k : ℕ) (f : C.compatible) (j : P.Index)
    {m : ℕ} (hm : m ≤ k) :
    (∑ z : CompactJets.Index (Fin r) n m,
      ‖partialL2 (Pi.basisFun ℝ (Fin n)) volume z.2.2 (C.sobolevCoordinateLM P j z.1 f)‖) ≤
      (Fintype.card (CompactJets.Index (Fin r) n m) : ℝ) * ‖C.sobolevJetLM P k f‖ := by
  calc
    _ ≤ ∑ _z : CompactJets.Index (Fin r) n m,‖C.sobolevJetLM P k f‖ := by
      apply Finset.sum_le_sum
      intro z _
      exact PiLp.norm_apply_le (C.sobolevJetLM P k f)
        (j,z.1,⟨⟨z.2.1.val,Nat.lt_succ_of_le ((Nat.le_of_lt_succ z.2.1.isLt).trans hm)⟩,z.2.2⟩)
    _ = _ := by simp

theorem overlap_partialL2_bound (k : ℕ) (i : Q.Index) (j : P.Index) (a : Fin r)
    {m : ℕ} (hm : m ≤ k) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ f : C.compatible,∀ α : MultiIndex n m,
      ‖partialL2 (Pi.basisFun ℝ (Fin n)) volume α (C.overlapCompact D P Q f i j a)‖ ≤
        c * ‖C.sobolevJetLM P k f‖ := by
  let e := D.mixedTransition C (Q.chart i) (P.chart j)
  have hφ : ContDiffOn ℝ ∞ e e.source :=
    SmoothChartLocalLp.transition_smooth (D.chart (Q.chart i)) (C.chart (P.chart j))
      (D.chart_smooth (Q.chart i)) (C.chart_smooth (P.chart j))
  have hψ : ContDiffOn ℝ 1 e.symm e.target := by
    change ContDiffOn ℝ 1 ((D.chart (Q.chart i)).symm.trans (C.chart (P.chart j))).symm _
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
    exact (SmoothChartLocalLp.transition_smooth (C.chart (P.chart j)) (D.chart (Q.chart i))
      (C.chart_smooth (P.chart j)) (D.chart_smooth (Q.chart i))).of_le (by simp)
  obtain ⟨c,hc,hbound⟩ := CompactJets.matrix_partialL2_bound (Pi.basisFun ℝ (Fin n)) volume e
    hφ hψ (C.overlapCarrier_compact D P Q i j) (C.overlapCarrier_subset D P Q i j)
    (C.overlapMatrix D P Q i j a) (C.overlapMatrix_smooth D P Q i j a) m
  refine ⟨c * Fintype.card (CompactJets.Index (Fin r) n m),mul_nonneg hc (by positivity),?_⟩
  intro f α
  have H := hbound (fun b ↦ C.sobolevCoordinateLM P j b f) (C.overlapCompact D P Q f i j a)
    (C.overlapCoordinate_tsupport D P Q f i j a) (C.overlapCoordinate_matrix D P Q f i j a) α
  exact (H.trans (mul_le_mul_of_nonneg_left (C.sobolev_sourceJetSum_le P k f j hm) hc)).trans_eq
    (mul_assoc _ _ _).symm

theorem sobolev_targetPartial_bound (k : ℕ) (i : Q.Index) (a : Fin r)
    {m : ℕ} (hm : m ≤ k) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ f : C.compatible,∀ α : MultiIndex n m,
      ‖partialL2 (Pi.basisFun ℝ (Fin n)) volume α
        (D.sobolevCoordinateLM Q i a (C.changeCover D f))‖ ≤ c * ‖C.sobolevJetLM P k f‖ := by
  choose c hc hbound using fun j : P.Index ↦ C.overlap_partialL2_bound D P Q k i j a hm
  refine ⟨∑ j,c j,Finset.sum_nonneg (fun j _ ↦ hc j),?_⟩
  intro f α
  rw [← C.overlapCompact_sum D P Q f i a,map_sum]
  calc
    _ ≤ ∑ j : P.Index,‖partialL2 (Pi.basisFun ℝ (Fin n)) volume α
      (C.overlapCompact D P Q f i j a)‖ := norm_sum_le _ _
    _ ≤ ∑ j : P.Index,c j * ‖C.sobolevJetLM P k f‖ :=
      Finset.sum_le_sum (fun j _ ↦ hbound j f α)
    _ = _ := (Finset.sum_mul _ _ _).symm

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B]
  [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem sobolevJet_norm_le_sum (k : ℕ) (v : C.SobolevJetSpace P k) :
    ‖v‖ ≤ ∑ z : C.SobolevJetIndex P k,‖v z‖ := by
  have hnonneg : 0 ≤ ∑ z : C.SobolevJetIndex P k,‖v z‖ :=
    Finset.sum_nonneg (fun z _ ↦ norm_nonneg _)
  have hs : ‖v‖^2 ≤ (∑ z : C.SobolevJetIndex P k,‖v z‖)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ z : C.SobolevJetIndex P k,(∑ w : C.SobolevJetIndex P k,‖v w‖)*‖v z‖ := by
        apply Finset.sum_le_sum
        intro z _
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun w _ ↦ norm_nonneg (v w)) (Finset.mem_univ z)) (norm_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; ring
  nlinarith [norm_nonneg v]

theorem sobolev_norm_change_bound (k : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ f : C.compatible,
      ‖D.sobolevInclusion Q k (C.changeCover D f)‖ ≤ c * ‖C.sobolevInclusion P k f‖ := by
  choose c hc hbound using fun z : D.SobolevJetIndex Q k ↦
    C.sobolev_targetPartial_bound D P Q k z.1 z.2.1 (Nat.le_of_lt_succ z.2.2.1.isLt)
  refine ⟨∑ z,c z,Finset.sum_nonneg (fun z _ ↦ hc z),?_⟩
  intro f
  rw [D.sobolev_norm_eq Q k,C.sobolev_norm_eq P k]
  calc
    _ ≤ ∑ z : D.SobolevJetIndex Q k,‖D.sobolevJetLM Q k (C.changeCover D f) z‖ :=
      D.sobolevJet_norm_le_sum Q k _
    _ ≤ ∑ z : D.SobolevJetIndex Q k,c z * ‖C.sobolevJetLM P k f‖ :=
      Finset.sum_le_sum (fun z _ ↦ hbound z f z.2.2.2)
    _ = _ := (Finset.sum_mul _ _ _).symm

end ANNS.SmoothBundle.CoordinateCover
