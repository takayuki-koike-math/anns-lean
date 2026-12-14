module

public import ANNS.ChapterI.EllipticTestOn
public import ANNS.ChapterI.EllipticMetricIntegral

/-! # The pointwise and integrated Hermitian products of smooth sections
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
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)
open scoped ComplexConjugate

theorem pointPair_swap (s f : C.compatible) (x : M) :
    conj (C.pointPair g s f x) = C.pointPair g f s x := (g.form x).conj_inner_symm _ _

theorem pointPair_vanish {s f : C.compatible} {x : M}
    (h : C.glue s x = 0 ∨ C.glue f x = 0) : C.pointPair g s f x = 0 := by
  let : InnerProductSpace.Core ℂ (B x) := g.form x
  unfold pointPair
  rcases h with h|h
  · rw [h]
    exact InnerProductSpace.Core.inner_zero_left _
  rw [h]
  exact InnerProductSpace.Core.inner_zero_right _

theorem pointPair_self (s : C.compatible) (x : M) :
    (C.pointPair g s s x).re = g.metricNorm x (C.glue s x)^2 :=
  (g.metricNorm_sq _ _).symm

theorem pointPair_add (s t f : C.compatible) (x : M) :
    C.pointPair g (s+t) f x = C.pointPair g s f x + C.pointPair g t f x := by
  change (g.form x).inner (C.globalEvaluation x (s+t)) _ = _
  rw [map_add,(g.form x).add_left]
  rfl

theorem pointPair_add_right (s t f : C.compatible) (x : M) :
    C.pointPair g f (s+t) x = C.pointPair g f s x + C.pointPair g f t x := by
  rw [← C.pointPair_swap g (s+t),C.pointPair_add,map_add,C.pointPair_swap,C.pointPair_swap]

theorem pointPair_neg (s t : C.compatible) (x : M) :
    C.pointPair g (-s) t x = -C.pointPair g s t x := by
  rw [← neg_one_smul ℂ s]
  change (g.form x).inner (C.globalEvaluation x ((-1:ℂ) • s)) _ = _
  rw [map_smul,(g.form x).smul_left,map_neg,map_one,neg_one_mul]
  rfl

theorem pointPair_sub (s t f : C.compatible) (x : M) :
    C.pointPair g (s-t) f x = C.pointPair g s f x - C.pointPair g t f x := by
  rw [sub_eq_add_neg,C.pointPair_add,C.pointPair_neg,sub_eq_add_neg]

variable [MeasurableSpace M] (μ : Measure M)

def paired (s f : C.compatible) := ∫ x,C.pointPair g s f x ∂μ

theorem paired_swap (s f : C.compatible) : conj (C.paired g μ s f) = C.paired g μ f s := by
  unfold paired
  rw [← integral_conj]
  simp_rw [C.pointPair_swap]

theorem paired_zero (f : C.compatible) : C.paired g μ 0 f = 0 := by
  have he : ∀ x,C.pointPair g 0 f x = 0 :=
    fun x ↦ C.pointPair_vanish g (.inl ((C.globalEvaluation x).map_zero))
  simp [paired,he]

end ANNS.SmoothBundle.CoordinateCover
