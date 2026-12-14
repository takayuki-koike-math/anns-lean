module

public import ANNS.ChapterI.EllipticGramWindows
public import ANNS.ChapterI.EllipticAbsoluteJacobian
public import ANNS.ChapterI.SmoothBundleTransitionBounds

/-! # Transport of weighted coordinates and of their integrals on compact sets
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

def transferBlock (i j : P.Index) (y : Chart n) : Block r :=
  let z := C.mixedTransition C (P.chart i) (P.chart j) y
  fun a b ↦ C.weightFunction P j z * C.mixedMatrix C (P.chart j) (P.chart i) z a b

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in

theorem gram_transition_smooth (i j : P.Index) :
    ContDiffOn ℝ ∞ (C.mixedTransition C (P.chart i) (P.chart j))
      (C.mixedTransition C (P.chart i) (P.chart j)).source :=
  SmoothChartLocalLp.transition_smooth _ _ (C.chart_smooth _) (C.chart_smooth _)

theorem transferBlock_apply (i j : P.Index) (f : C.compatible) {y : Chart n}
    (hy : y ∈ (C.mixedTransition C (P.chart i) (P.chart j)).source) :
    C.localVector P f j (C.mixedTransition C (P.chart i) (P.chart j) y) =
      packMatrix r (C.transferBlock P i j y) (C.coordinateValue f (P.chart i) y) := by
  let φ := C.mixedTransition C (P.chart i) (P.chart j)
  have hh : φ y ∈ (C.mixedTransition C (P.chart j) (P.chart i)).source := φ.mapsTo hy
  rw [C.localVector_eq P _ _ hh.1]
  funext a
  have he : C.coordinateValue f (P.chart j) (φ y) a =
      ∑ b,C.mixedMatrix C (P.chart j) (P.chart i) (φ y) a b *
        C.coordinateValue f (P.chart i) (φ.symm (φ y)) b :=
    C.coordinateFamily_mixed f _ _ hh a
  rw [φ.left_inv hy] at he
  change C.weightFunction P j (φ y) * C.coordinateValue f (P.chart j) (φ y) a = _
  rw [he,Finset.mul_sum,packMatrix_apply]
  exact Finset.sum_congr rfl (fun _ _ ↦ (mul_assoc _ _ _).symm)

theorem transferBlock_integral (i j : P.Index) (Q : Chart n → Block r)
    (hk : K ⊆ (C.mixedTransition C (P.chart i) (P.chart j)).source)
    (hK : IsCompact K) (s f : C.compatible) (hf : C.InChart (P.chart i) K f) :
    (∫ y,C.localEnergy P Q j s f y) = ∫ y in K,
      gramPair (pullBlock |(fderiv ℝ (C.mixedTransition C (P.chart i) (P.chart j)) y).det|
        (Q (C.mixedTransition C (P.chart i) (P.chart j) y)) (C.transferBlock P i j y))
        (C.coordinateValue s (P.chart i) y) (C.coordinateValue f (P.chart i) y) := by
  let φ := C.mixedTransition C (P.chart i) (P.chart j)
  have hz (y) (hy : y ∉ φ '' K) : C.localEnergy P Q j s f y = 0 := by
    apply C.localEnergy_zero
    intro ht
    refine Or.inr (hf _ ?_)
    rintro ⟨z,hz,he⟩
    apply hy
    refine ⟨z,hz,?_⟩
    change C.chart (P.chart j) ((C.chart (P.chart i)).symm z) = y
    rw [he,(C.chart _).right_inv ht]
  have hd : ∀ x ∈ K,HasFDerivWithinAt φ (fderiv ℝ φ x) K x := fun x hx ↦
    (((C.gram_transition_smooth P i j).contDiffAt
      (φ.open_source.mem_nhds (hk hx))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet hd (φ.injOn.mono hk)]
  apply setIntegral_congr_fun hK.measurableSet
  intro y hy
  dsimp only
  rw [localEnergy,C.transferBlock_apply P i j s (hk hy),C.transferBlock_apply P i j f (hk hy),
    gramPair_pullBlock]

variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]

theorem transferBlock_smooth (i j : P.Index) (a b : Fin r) :
    ContDiffOn ℝ ∞ (fun y ↦ C.transferBlock P i j y a b)
      (C.mixedTransition C (P.chart i) (P.chart j)).source := by
  have h := C.gram_transition_smooth P i j
  have hm := (C.mixedTransition C (P.chart i) (P.chart j)).mapsTo
  exact ((C.weightFunction_smooth P j).comp h (fun y hy ↦ (hm hy).1)).mul
    ((C.mixedMatrix_smooth C (P.chart j) (P.chart i) a b).comp h hm)

end ANNS.SmoothBundle.CoordinateCover
