module

public import ANNS.ChapterI.CircleSmoothFourierNorm
public import ANNS.ChapterI.CircleContinuousFourier

/-! # Smooth circle functions inside the Fourier Sobolev space

These are actual continuous functions on `AddCircle (2*pi)` whose periodic
lift is smooth. Their Fourier map is linear and injective, agrees with the
actual L² class, and has dense range in every natural Sobolev order.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
open Set Function Filter Topology MeasureTheory
open scoped lp ContDiff Classical

namespace ANNS.CircleSobolev

local instance smooth_functions_period_pos : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def smoothCircle : Submodule ℂ C(AddCircle (2*Real.pi),ℂ) where
  carrier := {f | ContDiff ℝ ∞ (fun x : ℝ ↦ f (x : AddCircle (2*Real.pi)))}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : ℝ ↦ (0 : ℂ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ (fun x : ℝ ↦ f (x : AddCircle (2*Real.pi))) at hf
    change ContDiff ℝ ∞ (fun x : ℝ ↦ g (x : AddCircle (2*Real.pi))) at hg
    change ContDiff ℝ ∞ (fun x : ℝ ↦ f (x : AddCircle (2*Real.pi))+g (x : AddCircle (2*Real.pi)))
    exact hf.add hg
  smul_mem' c f hf := by
    change ContDiff ℝ ∞ (fun x : ℝ ↦ c • f (x : AddCircle (2*Real.pi)))
    exact ContDiff.const_smul c hf

theorem smoothCircle_contDiff (f : smoothCircle) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ f.val (x : AddCircle (2*Real.pi))) := by
  exact f.property

theorem smoothCircle_periodic (f : smoothCircle) :
    Periodic (fun x : ℝ ↦ f.val (x : AddCircle (2*Real.pi))) (2*Real.pi) := by
  intro x
  simp

theorem periodicCoefficient_coe (f : AddCircle (2*Real.pi) → ℂ) (n : ℤ) :
    periodicCoefficient (fun x : ℝ ↦ f (x : AddCircle (2*Real.pi))) n=fourierCoeff f n := by
  unfold periodicCoefficient
  rw [fourierCoeffOn_eq_integral]
  convert (fourierCoeff_eq_intervalIntegral f n 0).symm using 1
  simp

theorem coefficient_add (k : ℕ) (u v : Space k) (n : ℤ) :
    coefficient k (u+v) n=coefficient k u n+coefficient k v n := by
  simp [coefficient,add_div]

theorem coefficient_smul (k : ℕ) (c : ℂ) (u : Space k) (n : ℤ) :
    coefficient k (c • u) n=c*coefficient k u n := by
  simp [coefficient,mul_div_assoc]

def smoothFourier (k : ℕ) (f : smoothCircle) : Space k :=
  smoothPeriodicToSpace k (fun x : ℝ ↦ f.val (x : AddCircle (2*Real.pi))) (smoothCircle_contDiff f)
    (smoothCircle_periodic f)

theorem smoothFourier_coefficient (k : ℕ) (f : smoothCircle) (n : ℤ) :
    coefficient k (smoothFourier k f) n=fourierCoeff f.val n := by
  rw [smoothFourier,smoothPeriodicToSpace_coefficient,periodicCoefficient_coe]

def smoothFourierLM (k : ℕ) : smoothCircle →ₗ[ℂ] Space k where
  toFun := smoothFourier k
  map_add' f g := by
    apply coefficient_injective k
    funext n
    rw [coefficient_add,smoothFourier_coefficient,smoothFourier_coefficient,smoothFourier_coefficient]
    exact congrFun (fourierCoeff.add
      (f.val.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.val.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))) n
  map_smul' c f := by
    apply coefficient_injective k
    funext n
    rw [coefficient_smul,smoothFourier_coefficient,smoothFourier_coefficient]
    exact fourierCoeff.const_smul f.val c n

theorem smoothFourierLM_coefficient (k : ℕ) (f : smoothCircle) (n : ℤ) :
    coefficient k (smoothFourierLM k f) n=fourierCoeff f.val n := smoothFourier_coefficient k f n

theorem toCircleL2_smooth (k : ℕ) (f : smoothCircle) :
    toCircleL2 k (smoothFourierLM k f)=
      ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ f.val := by
  apply (fourierBasis (T := 2*Real.pi)).repr.injective
  apply lp.ext
  funext n
  simp only [fourierBasis_repr,toCircleL2_coefficient,smoothFourierLM_coefficient,fourierCoeff_toLp]

theorem smoothFourierLM_injective (k : ℕ) : Injective (smoothFourierLM k) := by
  intro f g h
  apply Subtype.ext
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 2*Real.pi))
  rw [← toCircleL2_smooth k f,← toCircleL2_smooth k g,h]

def smoothFourierMonomial (n : ℤ) : smoothCircle :=
  ⟨fourier n,by
    change ContDiff ℝ ∞ (fun x : ℝ ↦ fourier n (x : AddCircle (2*Real.pi)))
    simp only [fourier_coe_apply]
    have hr : ContDiff ℝ ∞ (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
    exact ((contDiff_const.mul hr).div_const _).cexp⟩

theorem smoothFourierLM_single_mem (k : ℕ) (n : ℤ) (c : ℂ) :
    (normalizedEquiv k).symm (lp.single 2 n c) ∈ LinearMap.range (smoothFourierLM k) := by
  refine ⟨(c/(rootWeight k n : ℂ)) • smoothFourierMonomial n,?_⟩
  apply coefficient_injective k
  funext m
  rw [smoothFourierLM_coefficient]
  change fourierCoeff ((c/(rootWeight k n : ℂ)) • (fourier n : AddCircle (2*Real.pi) → ℂ)) m=_
  rw [fourierCoeff.const_smul,fourierCoeff_fourier]
  simp only [coefficient,LinearIsometryEquiv.apply_symm_apply,lp.coeFn_single,smul_eq_mul]
  by_cases hm : m=n
  · subst m
    simp
  · simp only [Pi.single_eq_of_ne hm,mul_zero,zero_div]

theorem smoothFourierLM_dense (k : ℕ) : DenseRange (smoothFourierLM k) := by
  intro u
  have h := ((normalizedEquiv k).symm.toContinuousLinearEquiv.toContinuousLinearMap).hasSum
    (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) (normalizedEquiv k u))
  change HasSum (fun n ↦ (normalizedEquiv k).symm (lp.single 2 n (normalizedEquiv k u n)))
    ((normalizedEquiv k).symm (normalizedEquiv k u)) at h
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  apply isClosed_closure.mem_of_tendsto h
  exact Filter.Eventually.of_forall fun s ↦ subset_closure
    (Submodule.sum_mem _ (fun n _ ↦ smoothFourierLM_single_mem k n (normalizedEquiv k u n)))

theorem smoothFourierLM_annsNorm_sq (k : ℕ) (f : smoothCircle) :
    (annsNorm k (smoothFourierLM k f))^2=
      ∑ m ∈ Finset.range (k+1),∫ x in 0..2*Real.pi,
        ‖iteratedDeriv m (fun y : ℝ ↦ f.val (y : AddCircle (2*Real.pi))) x‖^2 :=
  smoothPeriodicToSpace_annsNorm_sq k _ (smoothCircle_contDiff f) (smoothCircle_periodic f)

end ANNS.CircleSobolev
