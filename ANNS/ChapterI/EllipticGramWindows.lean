module

public import ANNS.ChapterI.EllipticGramProduct

/-! # Local contribution of a chart, including cutoffs whose support misses the chosen point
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

structure Contribution (i j : P.Index) (Q : Chart n → Block r) (U : Set (Chart n))
    (D : Chart n → Block r) : Prop where
  smooth : ∀ a b,ContDiffOn ℝ ∞ (fun y ↦ D y a b) U
  nonneg : ∀ y ∈ U,∀ v : Fiber r,0 ≤ (gramPair (D y) v v).re
  strict : i = j → ∀ y ∈ U,PositiveBlock (D y)
  integral : ∀ K ⊆ U,IsCompact K → ∀ s f : C.compatible,C.InChart (P.chart i) K f →
    (∫ y,C.localEnergy P Q j s f y) = ∫ y in K,
      gramPair (D y) (C.coordinateValue s (P.chart i) y) (C.coordinateValue f (P.chart i) y)

theorem gram_inactive (i j : P.Index) (Q : Chart n → Block r) (hne : i ≠ j)
    (hu : ∀ y ∈ U, (C.chart (P.chart i)).symm y ∉ tsupport (P.weight j)) :
    C.Contribution P i j Q U 0 := by
  refine ⟨fun _ _ ↦ contDiffOn_const, fun _ _ _ ↦ by simp [gramPair],
    fun h ↦ (hne h).elim,?_⟩
  intro K hk _ s f hf
  have hz (y : Chart n) : C.localEnergy P Q j s f y = 0 := by
    apply C.localEnergy_zero
    intro hy
    by_cases hh : (C.chart (P.chart j)).symm y ∈ (C.chart (P.chart i)).symm '' K
    · obtain ⟨x,hx,he⟩ := hh
      exact Or.inl (image_eq_zero_of_notMem_tsupport (he ▸ hu x (hk hx)))
    exact Or.inr (hf _ hh)
  simp [hz,gramPair]

end ANNS.SmoothBundle.CoordinateCover
