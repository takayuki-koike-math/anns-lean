module

public import ANNS.ChapterI.EllipticTopConvergence
public import ANNS.ChapterI.SobolevRellich
public import ANNS.ChapterI.SobolevNormComparison

/-! # Local tests for null sequences in the Sobolev completion

Every coordinate word is controlled by the corresponding sorted jet.
For the converse a finite sum of the actual L² coordinate norms suffices.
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
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))


variable {k : ℕ} {f : ℕ → C.compatible}

theorem sobolev_null_jet (h : Tendsto (fun t ↦ C.sobolevInclusion P k (f t)) atTop (𝓝 0))
    (i : P.Index) (a : Fin r) {j : ℕ} (hj : j ≤ k) (α : MultiIndex n j) :
    Tendsto (fun t ↦ ‖jet α (C.sobolevCoordinateLM P i a (f t))‖) atTop (𝓝 0) := by
  let z : C.SobolevJetIndex P k := (i,a,⟨⟨j,Nat.lt_succ_of_le hj⟩,α⟩)
  apply squeeze_zero (fun t ↦ norm_nonneg _) _ (tendsto_zero_iff_norm_tendsto_zero.mp h)
  intro t
  have he := C.sobolevJetCoordinate_norm_le P k z (C.sobolevInclusion P k (f t))
  rw [sobolevJetCoordinate_inclusion] at he
  exact he

theorem sobolev_null_words (h : Tendsto (fun t ↦ C.sobolevInclusion P k (f t)) atTop (𝓝 0))
    (i : P.Index) (a : Fin r) (U K : Set (Fin n → ℝ)) :
    NullJets U K k (fun t ↦ C.sobolevCoordinate P (f t) i a) where
  smooth t := (C.sobolevCoordinate_smooth P (f t) i a).contDiffOn
  small w hw := by
    obtain ⟨α,hα⟩ := index_of_word w rfl
    apply Vanishes.of_ae _ (C.sobolev_null_jet P h i a hw α)
    intro t
    refine (jet_ae α _).trans (Eventually.of_forall fun x ↦ ?_)
    exact (diff_index isOpen_univ (C.sobolevCoordinate_smooth P (f t) i a).contDiffOn
      hα (mem_univ x)).symm

theorem sobolev_coordinate_support (s : C.compatible) (i : P.Index) (a : Fin r) :
    tsupport (C.sobolevCoordinateLM P i a s).val.val ⊆ C.sobolevCarrier P i :=
  LocalCalculus.indicator_tsupport_subset (C.sobolevCarrier_compact P i).isClosed
    (C.sobolevRaw_zero P s i a)

theorem sobolev_null_of_jets (h : ∀ (i : P.Index) (a : Fin r) (j : ℕ), j ≤ k →
    ∀ α : MultiIndex n j, Tendsto (fun t ↦ ‖jet α (C.sobolevCoordinateLM P i a (f t))‖)
      atTop (𝓝 0)) : Tendsto (fun t ↦ C.sobolevInclusion P k (f t)) atTop (𝓝 0) := by
  have ht (z : C.SobolevJetIndex P k) :
      Tendsto (fun t ↦ ‖C.sobolevJetLM P k (f t) z‖) atTop (𝓝 0) :=
    h z.1 z.2.1 _ (Nat.le_of_lt_succ z.2.2.1.isLt) z.2.2.2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [sobolev_norm_eq]
  apply squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ C.sobolevJet_norm_le_sum P k _)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun z _ ↦ ht z)

end ANNS.SmoothBundle.CoordinateCover
