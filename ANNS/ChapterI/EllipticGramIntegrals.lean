module

public import ANNS.ChapterI.EllipticGramWindows

/-! # Local matrix pairings as finite sums of scalar test pairings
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

variable {D : Chart n → Block r}
open scoped ComplexConjugate

theorem gram_integral (j : C.Index) (hk : K ⊆ U) (hK : IsCompact K)
    (hu : U ⊆ (C.chart j).target) (hd : ∀ a b,ContDiffOn ℝ ∞ (fun y ↦ D y a b) U)
    (s f : C.compatible) (hf : C.InChart j K f) :
    (∫ y in K,gramPair (D y) (C.coordinateValue s j y) (C.coordinateValue f j y)) =
      ∑ a,testPair (C.frameComponent j D s a) (fun y ↦ C.coordinateValue f j y a) := by
  have h₁ (g : C.compatible) (a : Fin r) :
      ContDiffOn ℝ ∞ (fun y ↦ C.coordinateValue g j y a) U :=
    ((g.val j a).property.1.mono hu)
  have h₂ (a : Fin r) : ContDiffOn ℝ ∞ (C.frameComponent j D s a) U := by
    unfold frameComponent
    simp only [packMatrix_apply]
    exact ContDiffOn.sum fun b _ ↦ (hd a b).mul (h₁ s b)
  have hi (a : Fin r) : IntegrableOn (fun y ↦ conj (C.frameComponent j D s a y) *
      C.coordinateValue f j y a) K :=
    ((((Complex.conjCLE.contDiff.comp_contDiffOn (h₂ a)).mul (h₁ f a)).continuousOn).mono
      hk).integrableOn_compact hK
  change (∫ y in K,∑ a,conj (C.frameComponent j D s a y) * C.coordinateValue f j y a) = _
  rw [integral_finsetSum _ (fun a _ ↦ hi a)]
  apply Finset.sum_congr rfl
  intro a _
  unfold testPair
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [C.coordinate_inChart j hf a y hy (hk.trans hu),mul_zero]

theorem gram_sum_formula (h : C.GramFormula P e G) (i : P.Index)
    (hu : U ⊆ C.weightWindow P i) {L : P.Index → Chart n → Block r}
    (hl : ∀ j,C.Contribution P i j (G j) U (L j)) :
    FrameWeight U (fun y ↦ ∑ j,L j y) ∧
    C.FrameFormula P e (P.chart i) U (fun y ↦ ∑ j,L j y) := by
  have h₁ (g : C.compatible) (a : Fin r) :
      ContDiffOn ℝ ∞ (fun y ↦ C.coordinateValue g (P.chart i) y a) U :=
    ((g.val (P.chart i) a).property.1.mono (hu.trans inter_subset_left))
  have hs (a b : Fin r) : ContDiffOn ℝ ∞ (fun y ↦ (∑ j,L j y) a b) U := by
    simp only [Finset.sum_apply]
    exact ContDiffOn.sum fun j _ ↦ (hl j).smooth a b
  have hp (y) (hy : y ∈ U) : PositiveBlock (∑ j,L j y) :=
    positive_sum (G := fun j ↦ L j y) i ((hl i).strict rfl y hy) (fun j ↦ (hl j).nonneg y hy)
  refine ⟨⟨hs,fun y hy ↦ (hp y hy).injective⟩,?_⟩
  intro K hk hK s f hf
  have hi (j : P.Index) : IntegrableOn (fun y ↦ gramPair (L j y)
      (C.coordinateValue s (P.chart i) y) (C.coordinateValue f (P.chart i) y)) K :=
    ((gramPair_smooth (D := L j) ((hl j).smooth) (h₁ s) (h₁ f)).continuousOn.mono hk).integrableOn_compact hK
  rw [h.formula,← C.gram_integral (D := fun y ↦ ∑ j,L j y) _ hk hK
    (hu.trans inter_subset_left) hs s f hf]
  simp only [gramPair_sum]
  rw [integral_finsetSum _ (fun j _ ↦ hi j)]
  exact Finset.sum_congr rfl fun j _ ↦ (hl j).integral K hk hK s f hf

end ANNS.SmoothBundle.CoordinateCover
