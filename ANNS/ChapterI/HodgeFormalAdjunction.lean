module

public import ANNS.ChapterI.HodgeAdjoint
public import ANNS.ChapterI.HodgePair
public import ANNS.ChapterI.EllipticTestInduction

/-! # Global formal adjunction with either input compactly supported, and uniqueness of the formal adjoint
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

namespace ANNS.Hodge
open EllipticLocal CoordinatePDE SmoothFields SmoothPartials BundleConnection SmoothBundle.CoordinateCover

open scoped Bundle ComplexConjugate
variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) B)
    {p q t m l : ℕ}

attribute [local instance] modelGroup modelReal modelComplex oneGroup oneReal oneComplex

attribute [local instance] altGroup

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
attribute [local instance] altNorm altComplex
variable [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

variable {A} (G : Geometry A)
variable [T2Space M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n μ)
variable (P : Operator A p q 1)

include hμ in
theorem paired_dagger (f : Forms A q) (v : Forms A p)
    (h : (A.formCover (Fin q)).TestOn univ f ∨ (A.formCover (Fin p)).TestOn univ v) :
    G.pair μ f (P.map v) = G.pair μ ((dagger G P).map f) v := by
  let : IsLocallyFiniteMeasure μ := hμ.locallyFinite
  let Q := dagger G P
  rcases h with h | h
  · refine (A.formCover (Fin q)).test_induction
      (fun t ↦ G.pair μ t (P.map v) = G.pair μ (Q.map t) v) ?_ ?_ ?_ f h
    · rw [map_zero,G.pair_zero,G.pair_zero]
    · intro a b ha hb he he'
      rw [map_add,G.pair_add μ (.inl ha) (.inl hb),
        G.pair_add μ (.inl (Q.test ha)) (.inl (Q.test hb)),he,he']
    · intro x
      obtain ⟨j,hj⟩ := A.coefficientCover.covers x
      refine ⟨_,(A.chart j).open_source,hj,fun t ht ↦ ?_⟩
      exact chart_transpose G hμ P j t (Q.map t) v (.inl ht) (.inl (Q.test ht))
        (fun _ hy _ ↦ Q.apply t j hy)
  · refine (A.formCover (Fin p)).test_induction
      (fun t ↦ G.pair μ f (P.map t) = G.pair μ (Q.map f) t) ?_ ?_ ?_ v h
    · rw [map_zero,G.pair_zero_right,G.pair_zero_right]
    · intro a b ha hb he he'
      rw [map_add,G.pair_add_right μ (.inl (P.test ha)) (.inl (P.test hb)),
        G.pair_add_right μ (.inl ha) (.inl hb),he,he']
    · intro x
      obtain ⟨j,hj⟩ := A.coefficientCover.covers x
      refine ⟨_,(A.chart j).open_source,hj,fun t ht ↦ ?_⟩
      exact chart_transpose G hμ P j f (Q.map f) t (.inr ht) (.inr ht)
        (fun _ hy _ ↦ Q.apply f j hy)

include hμ in
theorem dagger_unique (f : Forms A q) (u : Forms A p)
    (h : ∀ v,(A.formCover (Fin p)).TestOn univ v → G.pair μ f (P.map v) = G.pair μ u v) :
    (dagger G P).map f = u := by
  let : IsLocallyFiniteMeasure μ := hμ.locallyFinite
  let : μ.IsOpenPosMeasure := hμ.openPos
  apply (A.formCover (Fin p)).glue_injective
  funext x
  exact (A.formCover (Fin p)).paired_separates (G.metric p) μ isOpen_univ
    (fun v hv ↦ (paired_dagger G hμ P f v (.inr hv)).symm.trans (h v hv)) x (mem_univ _)

end ANNS.Hodge
