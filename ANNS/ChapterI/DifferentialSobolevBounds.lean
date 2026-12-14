module

public import ANNS.ChapterI.DifferentialSobolevCoordinates
public import ANNS.ChapterI.SobolevNormComparison

/-! # The basic Sobolev bound for an actual differential operator

An operator of order at most m is bounded from W^(k+m,2) to W^(k,2).
The constant is derived from its smooth coefficients, compact chart
overlaps and the actual partition. This is the forward differential
estimate (32); no elliptic estimate is assumed or asserted here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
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
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)

theorem differentialPiece_partialL2_bound (k : ℕ) (i j : P.Index) (a : Fin r)
    {q : ℕ} (hq : q ≤ k) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ f : C.compatible,∀ α : MultiIndex n q,
      ‖partialL2 (Pi.basisFun ℝ (Fin n)) volume α (C.differentialPiece P Q f i j a)‖ ≤
        c * ‖C.sobolevJetLM P (k+m) f‖ := by
  let e := C.mixedTransition C (P.chart i) (P.chart j)
  have hφ : ContDiffOn ℝ ∞ e e.source :=
    SmoothChartLocalLp.transition_smooth (C.chart (P.chart i)) (C.chart (P.chart j))
      (C.chart_smooth (P.chart i)) (C.chart_smooth (P.chart j))
  have hψ : ContDiffOn ℝ 1 e.symm e.target := by
    change ContDiffOn ℝ 1 ((C.chart (P.chart i)).symm.trans (C.chart (P.chart j))).symm _
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
    exact (SmoothChartLocalLp.transition_smooth (C.chart (P.chart j)) (C.chart (P.chart i))
      (C.chart_smooth (P.chart j)) (C.chart_smooth (P.chart i))).of_le (by simp)
  obtain ⟨c,hc,hbound⟩ := CompactDifferentialBounds.expression_partialL2_bound
    (Pi.basisFun ℝ (Fin n)) volume e hφ hψ
    (C.overlapCarrier_compact C P P i j) (C.overlapCarrier_subset C P P i j)
    (fun z : DifferentialTerm n r m ↦ z.1.1.val) (fun z ↦ z.1.2)
    (C.differentialOuter P Q i a) (C.differentialOuter_smooth P Q i j a)
    (fun z b ↦ C.pieceTransitionMatrix P i j z.2 b)
    (fun z b ↦ C.pieceTransitionMatrix_smooth P i j z.2 b)
    q m (fun z ↦ Nat.le_of_lt_succ z.1.1.isLt)
  refine ⟨c * Fintype.card (CompactJets.Index (Fin r) n (q+m)),mul_nonneg hc (by positivity),?_⟩
  intro f α
  have H := hbound (fun b ↦ C.sobolevCoordinateLM P j b f) (C.differentialPiece P Q f i j a)
    (C.differentialPiece_tsupport P Q f i j a) (C.differentialPiece_expression P Q f i j a) α
  exact (H.trans (mul_le_mul_of_nonneg_left
    (C.sobolev_sourceJetSum_le P (k+m) f j (Nat.add_le_add_right hq m)) hc)).trans_eq
      (mul_assoc _ _ _).symm

theorem differentialTarget_partialL2_bound (k : ℕ) (i : P.Index) (a : Fin r)
    {q : ℕ} (hq : q ≤ k) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ f : C.compatible,∀ α : MultiIndex n q,
      ‖partialL2 (Pi.basisFun ℝ (Fin n)) volume α (C.sobolevCoordinateLM P i a (Q.map f))‖ ≤
        c * ‖C.sobolevJetLM P (k+m) f‖ := by
  choose c hc hbound using fun j : P.Index ↦ C.differentialPiece_partialL2_bound P Q k i j a hq
  refine ⟨∑ j,c j,Finset.sum_nonneg (fun j _ ↦ hc j),?_⟩
  intro f α
  rw [← C.differentialPiece_sum P Q f i a,map_sum]
  calc
    _ ≤ ∑ j : P.Index,‖partialL2 (Pi.basisFun ℝ (Fin n)) volume α
      (C.differentialPiece P Q f i j a)‖ := norm_sum_le _ _
    _ ≤ ∑ j : P.Index,c j * ‖C.sobolevJetLM P (k+m) f‖ :=
      Finset.sum_le_sum (fun j _ ↦ hbound j f α)
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem differentialSobolev_bound (k : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ f : C.compatible,
      ‖C.sobolevInclusion P k (Q.map f)‖ ≤ c * ‖C.sobolevInclusion P (k+m) f‖ := by
  choose c hc hbound using fun z : C.SobolevJetIndex P k ↦
    C.differentialTarget_partialL2_bound P Q k z.1 z.2.1 (Nat.le_of_lt_succ z.2.2.1.isLt)
  refine ⟨∑ z,c z,Finset.sum_nonneg (fun z _ ↦ hc z),?_⟩
  intro f
  rw [C.sobolev_norm_eq P k,C.sobolev_norm_eq P (k+m)]
  calc
    _ ≤ ∑ z : C.SobolevJetIndex P k,‖C.sobolevJetLM P k (Q.map f) z‖ :=
      C.sobolevJet_norm_le_sum P k _
    _ ≤ ∑ z : C.SobolevJetIndex P k,c z * ‖C.sobolevJetLM P (k+m) f‖ :=
      Finset.sum_le_sum (fun z _ ↦ hbound z f z.2.2.2)
    _ = _ := (Finset.sum_mul _ _ _).symm

end ANNS.SmoothBundle.CoordinateCover
