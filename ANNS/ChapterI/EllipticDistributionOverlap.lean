module

public import ANNS.ChapterI.EllipticDistributionSection

/-! # Recovering the pointwise transition law from the distributional one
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
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)

variable {T : C.DistributionSection} {v : C.Index → Fin r → Chart n → ℂ}

def moveCoefficient (j k : C.Index) (a : Fin r) (w : Fin r → Chart n → ℂ) (y : Chart n) :=
  ∑ b,C.mixedMatrix C j k y a b * w b (C.mixedTransition C j k y)

theorem moveCoefficient_smooth (j k : C.Index) (a : Fin r) {w : Fin r → Chart n → ℂ}
    (hw : ∀ b,ContDiffOn ℝ ∞ (w b) (C.chart k).target) :
    ContDiffOn ℝ ∞ (C.moveCoefficient j k a w) (C.mixedTransition C j k).source :=
  ContDiffOn.sum fun b _ ↦ (C.mixedMatrix_smooth C j k a b).mul
    ((hw b).comp (C.density_transition_smooth j k)
      (fun _ hy ↦ ((C.mixedTransition C j k).mapsTo hy).1))

theorem moveCoefficient_integral (j k : C.Index) (a : Fin r) {w : Fin r → Chart n → ℂ}
    (hw : ∀ b,ContDiffOn ℝ ∞ (w b) (C.chart k).target)
    {f : Chart n → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (C.mixedTransition C j k).source) :
    densityPair (C.moveCoefficient j k a w) f =
      ∑ b,densityPair (w b) (C.moveComponent j k a b f) := by
  let e := C.mixedTransition C j k
  let G := fun b y ↦ C.mixedMatrix C j k y a b * w b (e y)
  have hi (b) : Integrable (fun y ↦ G b y * f y) volume :=
    density_integrable e.open_source ((C.mixedMatrix_smooth C j k a b).mul
      ((hw b).comp (C.density_transition_smooth j k) (fun _ hy ↦ (e.mapsTo hy).1))) hf hc hs
  have he : densityPair (C.moveCoefficient j k a w) f = ∑ b,densityPair (G b) f := by
    unfold densityPair moveCoefficient
    simp only [Finset.sum_mul]
    exact integral_finsetSum _ fun b _ ↦ hi b
  rw [he]
  exact Finset.sum_congr rfl fun b _ ↦ (C.moveComponent_integral j k a b hf hc hs _).symm

theorem distribution_transition
    (hs : ∀ j a,ContDiffOn ℝ ∞ (v j a) (C.chart j).target)
    (ht : ∀ j,IsRepresentative (T.coeff j) (v j) (C.chart j).target)
    (j k : C.Index) (a : Fin r) :
    EqOn (v j a) (C.moveCoefficient j k a (v k)) (C.mixedTransition C j k).source := by
  let e := C.mixedTransition C j k
  apply density_unique e.open_source ((hs j a).mono inter_subset_left)
    (C.moveCoefficient_smooth j k a (hs k))
  intro f hf hc h
  rw [← ht j a f hf hc (h.trans inter_subset_left),T.transition j k a f hf hc h,
    C.moveCoefficient_integral j k a (hs k) hf hc h]
  apply Finset.sum_congr rfl
  intro b _
  obtain ⟨h1,h2,h3⟩ := C.moveComponent_test j k a b hf hc h
  exact ht k b _ h1 h2 h3

end ANNS.SmoothBundle.CoordinateCover
