module

public import ANNS.ChapterI.CircleFourierRegularity
public import ANNS.ChapterI.CircleSmoothFunctions

/-! # Smoothness is membership in every circle Sobolev order

The representatives at different orders are identified by their actual
Fourier coefficients. Thus an all-order assertion produces one genuine
smooth circle function, not a separate unrelated representative at each order.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

theorem continuous_eq_of_fourier {f g : C(AddCircle (2*Real.pi),ℂ)}
    (h : ∀ n : ℤ,fourierCoeff f n=fourierCoeff g n) : f=g := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 2*Real.pi))
  apply (fourierBasis (T := 2*Real.pi)).repr.injective
  apply lp.ext
  funext n
  simpa only [fourierBasis_repr,fourierCoeff_toLp] using h n

theorem smooth_of_all_sobolev {k : ℕ} (u : Space k)
    (hu : ∀ l : ℕ,∃ v : Space l,coefficient l v=coefficient k u) :
    ∃ f : smoothCircle,smoothFourierLM k f=u := by
  obtain ⟨v,hv⟩ := hu 1
  let f : C(AddCircle (2*Real.pi),ℂ) := continuousDerivative (by norm_num : 0 < 1) v
  have he (l : ℕ) (w : Space (l+1)) (hw : coefficient (l+1) w=coefficient k u) :
      f=continuousDerivative (Nat.zero_lt_succ l) w := by
    apply continuous_eq_of_fourier
    intro n
    change fourierCoeff (continuousDerivative (by norm_num : 0 < 1) v) n=_
    simp only [continuousDerivative_coefficients,pow_zero,one_mul]
    rw [hv,hw]
  have hs : ContDiff ℝ ∞ (fun t : ℝ ↦ f (t : AddCircle (2*Real.pi))) := by
    apply contDiff_infty.mpr
    intro l
    obtain ⟨w,hw⟩ := hu (l+1)
    rw [he l w hw]
    exact thetaRepresentative_contDiff (Nat.lt_succ_self l) w
  refine ⟨⟨f,hs⟩,?_⟩
  apply coefficient_injective k
  funext n
  rw [smoothFourierLM_coefficient]
  change fourierCoeff (continuousDerivative (by norm_num : 0 < 1) v) n=_
  simp only [continuousDerivative_coefficients,pow_zero,one_mul]
  exact congrFun hv n

theorem smooth_iff_all_sobolev (k : ℕ) (u : Space k) :
    u ∈ range (smoothFourierLM k) ↔
      ∀ l : ℕ,∃ v : Space l,coefficient l v=coefficient k u := by
  constructor
  · rintro ⟨f,rfl⟩ l
    refine ⟨smoothFourierLM l f,?_⟩
    funext n
    rw [smoothFourierLM_coefficient,smoothFourierLM_coefficient]
  · exact smooth_of_all_sobolev u

end ANNS.CircleSobolev
