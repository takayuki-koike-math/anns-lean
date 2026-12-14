module

public import ANNS.ChapterI.FiniteSupportJetComparison

/-! # Formula (28) generates the actual fixed-support Frechet topology, ANNS I.8.17 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open SmoothFunctions SmoothPartials

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B) {K : Set M}
    (P : FiniteCompactPieces (fun j ↦ (C.chart j).source) K)
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E)

theorem supportedFiniteCMseminorm_mono {n m : ℕ} (hn : n ≤ m) (f : C.supported K) :
    C.supportedFiniteCMseminorm P b n f ≤ C.supportedFiniteCMseminorm P b m f := by
  apply (C.finiteCMseminorm_le_iff P b f.val n (apply_nonneg _ _)).mpr
  intro j i q hq x α
  exact C.partial_le_finiteCMseminorm P b f.val m q (hq.trans hn) j i x α

variable [T2Space M] [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]

theorem partials_up_to_bound_by_finite_pieces (hK : IsClosed K) (j : C.Index) (i : Fin r)
    {S : Set E} (hS : IsCompact S) (hST : S ⊆ (C.chart j).target) (m : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ (f : C.supported K),∀ q ≤ m,∀ x ∈ S,∀ α : MultiIndex d q,
      ‖coordinatePartial b α (f.val.val j i).val x‖ ≤ c * C.supportedFiniteCMseminorm P b m f := by
  choose c hc hb using C.partial_bound_by_finite_pieces P b hK j i hS hST
  refine ⟨∑ q ∈ Finset.range (m+1),c q,Finset.sum_nonneg (fun q _ ↦ hc q),?_⟩
  intro f q hq x hx α
  exact (hb q f x hx α).trans ((mul_le_mul_of_nonneg_left
    (C.supportedFiniteCMseminorm_mono P b hq f) (hc q)).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun q _ ↦ hc q)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))) (apply_nonneg _ _)))

theorem supportedSeminorm_le_finiteCM (hK : IsClosed K) (a : C.SeminormIndex) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ f : C.supported K,
      C.supportedSeminorm b K a f ≤ c * C.supportedFiniteCMseminorm P b a.2.2.2 f := by
  obtain ⟨c,hc,hb⟩ := C.partials_up_to_bound_by_finite_pieces P b hK a.1 a.2.1
    ((C.compact a.1).compact a.2.2.1) ((C.compact a.1).subset a.2.2.1) a.2.2.2
  refine ⟨c,hc,?_⟩
  intro f
  have hnonneg : 0 ≤ c * C.supportedFiniteCMseminorm P b a.2.2.2 f := mul_nonneg hc (apply_nonneg _ _)
  change annsSeminorm b (C.chart a.1).open_target (C.compact a.1) a.2.2 (f.val.val a.1 a.2.1) ≤ _
  apply Seminorm.finset_sup_apply_le hnonneg
  intro q hq
  apply (ContinuousMap.norm_le _ hnonneg).mpr
  intro x
  apply (pi_norm_le_iff_of_nonneg hnonneg).mpr
  intro α
  rw [multiIndexJet_apply]
  exact hb f q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)) x.val x.property α

/-- I.8.17: the finite compact-piece formula generates the inherited fixed-support topology. -/
theorem supported_withFiniteCMseminorms (hK : IsClosed K) :
    WithSeminorms (C.supportedFiniteCMseminorm P b) := by
  classical
  apply (C.supported_withSeminorms b K).congr
  · intro m
    obtain ⟨s,c,_,hc⟩ := Seminorm.bound_of_continuous (C.supported_withSeminorms b K)
      (C.supportedFiniteCMseminorm P b m) (C.supportedFiniteCMseminorm_continuous P b m)
    exact ⟨s,c,hc⟩
  · intro a
    obtain ⟨c,hc,hb⟩ := C.supportedSeminorm_le_finiteCM P b hK a
    refine ⟨{a.2.2.2},c.toNNReal,?_⟩
    intro f
    rw [Finset.sup_singleton]
    change C.supportedSeminorm b K a f ≤
      (c.toNNReal : ℝ) * C.supportedFiniteCMseminorm P b a.2.2.2 f
    rw [Real.coe_toNNReal _ hc]
    exact hb f

theorem supported_finiteCM_bounded_iff (hK : IsClosed K) (A : Set (C.supported K)) :
    TVS.Bounded A ↔ ∀ m,BddAbove (C.supportedFiniteCMseminorm P b m '' A) :=
  TVS.bounded_iff_seminorm_bddAbove (C.supported_withFiniteCMseminorms P b hK) A

/-- Even at each fixed order, changing the finite compact pieces changes the norm only by a factor. -/
theorem finiteCM_choice_bound (Q : FiniteCompactPieces (fun j ↦ (C.chart j).source) K)
    (hK : IsClosed K) (m : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ f : C.supported K,
      C.supportedFiniteCMseminorm Q b m f ≤ c * C.supportedFiniteCMseminorm P b m f := by
  have hb (a : Q.Index × Fin r) := C.partials_up_to_bound_by_finite_pieces P b hK (Q.chart a.1) a.2
    (C.coordinatePiece_compact Q a.1) (C.coordinatePiece_subset Q a.1) m
  choose c hc hbound using hb
  refine ⟨∑ a,c a,Finset.sum_nonneg (fun a _ ↦ hc a),?_⟩
  intro f
  apply (C.finiteCMseminorm_le_iff Q b f.val m
    (mul_nonneg (Finset.sum_nonneg (fun a _ ↦ hc a)) (apply_nonneg _ _))).mpr
  intro j i q hq x α
  exact (hbound (j,i) f q hq x.val x.property α).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun a _ ↦ hc a) (Finset.mem_univ (j,i)))
      (apply_nonneg _ _))

end ANNS.SmoothBundle.CoordinateCover
