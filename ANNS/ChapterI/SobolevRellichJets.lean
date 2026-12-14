module

public import ANNS.ChapterI.RellichPartialDerivative
public import ANNS.ChapterI.SobolevWeakJets

/-! # Compactness of individual jet coordinates below the top order

All support and derivative bounds are proved on the partitioned smooth
sections of an arbitrary complex bundle. The ambient dimension and rank
may both be zero.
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
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.CompactSobolev

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))


theorem sobolevJetCoordinate_support (k : ℕ) (z : C.SobolevJetIndex P k)
    (f : C.compatible) :
    ∀ᵐ x ∂volume, x ∉ C.sobolevCarrier P z.1 →
      C.sobolevJetCoordinate P k z (C.sobolevInclusion P k f) x = 0 := by
  rw [sobolevJetCoordinate_inclusion]
  have hs := partial_tsupport_subset (Pi.basisFun ℝ (Fin n)) z.2.2.2
    (C.sobolevCoordinateLM P z.1 z.2.1 f)
  have hc : tsupport (C.sobolevCoordinate P f z.1 z.2.1) ⊆ C.sobolevCarrier P z.1 :=
    LocalCalculus.indicator_tsupport_subset (C.sobolevCarrier_compact P z.1).isClosed
      (C.sobolevRaw_zero P f z.1 z.2.1)
  filter_upwards [partialL2_ae (Pi.basisFun ℝ (Fin n)) volume z.2.2.2
    (C.sobolevCoordinateLM P z.1 z.2.1 f)] with x hx ht
  rw [hx]
  exact image_eq_zero_of_notMem_tsupport fun h ↦ ht (hc (hs h))

theorem sobolevJetCoordinate_shift {k l : ℕ} (h : k < l) (z : C.SobolevJetIndex P k)
    (f : C.compatible) (v : Fin n → ℝ) :
    let u := C.sobolevJetCoordinate P k z (C.sobolevInclusion P k f)
    ‖L2Translations.shift volume v u - u‖ ≤ (n : ℝ) * ‖C.sobolevInclusion P l f‖ * ‖v‖ := by
  dsimp only
  rw [sobolevJetCoordinate_inclusion]
  apply partial_translation
  intro i
  let j : Fin (l+1) := ⟨z.2.2.1.val + 1,by have := z.2.2.1.isLt; omega⟩
  let z' : C.SobolevJetIndex P l := (z.1,z.2.1,⟨j,raiseIndex z.2.2.2 i⟩)
  have he := C.sobolevJetCoordinate_norm_le P l z' (C.sobolevInclusion P l f)
  rw [sobolevJetCoordinate_inclusion] at he
  exact he

theorem sobolevJetCoordinate_compact {k l : ℕ} (h : k < l) (z : C.SobolevJetIndex P k) :
    IsCompactOperator ((C.sobolevJetCoordinate P k z).comp (C.sobolevLower P h.le)) := by
  apply rellich_operator volume (C.sobolevCarrier_compact P z.1) _ (C.sobolevInclusion_dense P l)
    _ (C := (n : ℝ)) (by positivity)
  · intro f
    rw [ContinuousLinearMap.comp_apply,sobolevLower_inclusion]
    exact C.sobolevJetCoordinate_support P k z f
  · intro f v
    rw [ContinuousLinearMap.comp_apply,sobolevLower_inclusion]
    exact C.sobolevJetCoordinate_shift P h z f v

end ANNS.SmoothBundle.CoordinateCover
