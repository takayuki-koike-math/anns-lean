module

public import ANNS.ChapterI.CompactDeRhamQuotient
public import ANNS.ChapterI.SmoothFormPullback

/-! # Actual compactly supported form pullback under smooth homeomorphisms

The support is bounded by the inverse image of the original compact support.
The actual derivative pullback is complex linear and commutes with the actual
exterior derivative. The inverse identity uses the Frechet chain rule.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactFormPullback
open CompactDeRham ExteriorDerivative

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : Opens E) (W : Opens V) (e : E ≃ₜ V)
    (he : ContDiff ℝ ∞ (e : E → V)) (hm : ∀ x,e x ∈ W ↔ x ∈ U) {p : ℕ}

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] he hm in
theorem pullback_support (η : Space (F := F) W p) :
    tsupport (FormPullback.pullback e (η : V → _)) ⊆ e.symm '' tsupport η := by
  apply closure_minimal _ (η.hasCompactSupport.image e.symm.continuous).isClosed
  intro x hx
  by_contra hn
  have hn' : e x ∉ tsupport η := fun h ↦ hn ⟨e x,h,e.symm_apply_apply x⟩
  apply hx
  simp only [FormPullback.pullback,image_eq_zero_of_notMem_tsupport hn']
  ext v
  rfl

def pullback : Space (F := F) W p →ₗ[ℂ] Space (F := F) U p where
  toFun η := ⟨FormPullback.pullback e (η : V → _),
    contDiffOn_univ.mp (FormPullback.pullback_smooth e η isOpen_univ he.contDiffOn
      η.contDiff.contDiffOn (mapsTo_univ _ _)),
    (η.hasCompactSupport.image e.symm.continuous).of_isClosed_subset (isClosed_tsupport _)
      (pullback_support W e η),by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := pullback_support W e η hx
        exact (hm (e.symm y)).mp (by simpa using η.tsupport_subset hy)⟩
  map_add' η ζ := by
    apply TestFunction.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  map_smul' c η := by
    apply TestFunction.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    rfl

theorem pullback_apply (η : Space (F := F) W p) (x : E) :
    pullback U W e he hm η x=(η (e x)).compContinuousLinearMap (fderiv ℝ e x) := rfl

theorem pullback_d (η : Space (F := F) W p) :
    d U p (pullback U W e he hm η)=pullback U W e he hm (d W p η) := by
  apply TestFunction.ext
  intro x
  change testD E F p U (pullback U W e he hm η) x=_
  rw [testD_apply]
  change extDeriv (FormPullback.pullback e (η : V → _)) x=
    (testD V F p W η (e x)).compContinuousLinearMap (fderiv ℝ e x)
  rw [testD_apply]
  exact FormPullback.pullback_extDeriv e η (η.contDiff.differentiable (by simp) (e x)) he.contDiffAt

theorem pullback_inverse (hi : ContDiff ℝ ∞ (e.symm : V → E))
    (hmi : ∀ y,e.symm y ∈ U ↔ y ∈ W) (η : Space (F := F) W p) :
    pullback W U e.symm hi hmi (pullback U W e he hm η)=η := by
  apply TestFunction.ext
  intro y
  apply ContinuousAlternatingMap.ext
  intro v
  change η (e (e.symm y)) (fun i ↦ fderiv ℝ e (e.symm y) (fderiv ℝ e.symm y (v i)))=η y v
  rw [e.apply_symm_apply]
  congr 1
  funext i
  have hid : (e : E → V) ∘ (e.symm : V → E)=id := funext e.apply_symm_apply
  have h := fderiv_comp y (he.differentiable (by simp) (e.symm y)) (hi.differentiable (by simp) y)
  rw [hid] at h
  have hv := congrArg (fun L : V →L[ℝ] V ↦ L (v i)) h.symm
  simpa using hv

end ANNS.CompactFormPullback
