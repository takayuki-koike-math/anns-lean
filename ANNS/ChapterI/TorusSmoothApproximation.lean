module

public import ANNS.ChapterI.TorusConvolutionIdentification
public import ANNS.ChapterI.ConcreteMollifiers

/-! # Appendix I.8.38(i): actual smooth periodic approximations

The normalized compact bump functions give concrete pointwise convolutions.
Their classes converge in torus L2, and their periodic lifts converge in L2
on every compact subset of the covering Euclidean space. Smoothness of the
lift and the representative identities are proved, not external inputs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped ContDiff

namespace ANNS.TorusL2

theorem convolutionL2_tendsto (n : ℕ) {ι : Type*} (θ : ι → (Fin n → ℝ) → ℝ)
    (hc : ∀ i,ContDiff ℝ ∞ (θ i)) (hk : ∀ i,HasCompactSupport (θ i))
    (hn : ∀ i y,0 ≤ θ i y) (hm : ∀ i,∫ y,θ i y=1)
    (l : Filter ι) (r : ι → ℝ) (hr : Tendsto r l (𝓝 0))
    (hs : ∀ i y,θ i y ≠ 0 → ‖y‖ ≤ r i) (u : Space n) :
    Tendsto (fun i ↦ convolutionL2 (hc i) (hk i) u) l (𝓝 u) := by
  simp_rw [← mollify_eq_convolutionL2]
  exact mollify_tendsto n θ (fun i ↦ (hc i).continuous) hk hn hm l r hr hs u

def smoothSequence (n : ℕ) (u : Space n) (k : ℕ) : C(Torus n,ℂ) :=
  convolutionCM (ConcreteMollifiers.smooth (Fin n → ℝ) volume k)
    (ConcreteMollifiers.compact (Fin n → ℝ) volume k) u

theorem smoothSequence_apply (n : ℕ) (u : Space n) (k : ℕ) (t : Torus n) :
    smoothSequence n u k t=
      ∫ y,ConcreteMollifiers.kernel (Fin n → ℝ) volume k y • u (t-quotientMap n y) := rfl

theorem smoothSequence_lift (n : ℕ) (u : Space n) (k : ℕ) :
    ContDiff ℝ ∞ (lift (smoothSequence n u k)) :=
  convolution_lift_smooth (ConcreteMollifiers.smooth (Fin n → ℝ) volume k)
    (ConcreteMollifiers.compact (Fin n → ℝ) volume k) (Lp.memLp u)

theorem smoothSequence_tendsto (n : ℕ) (u : Space n) :
    Tendsto (fun k ↦ ContinuousMap.toLp 2 (haar n) ℂ (smoothSequence n u k)) atTop (𝓝 u) :=
  convolutionL2_tendsto n (ConcreteMollifiers.kernel (Fin n → ℝ) volume)
    (ConcreteMollifiers.smooth (Fin n → ℝ) volume)
    (ConcreteMollifiers.compact (Fin n → ℝ) volume)
    (ConcreteMollifiers.nonneg (Fin n → ℝ) volume)
    (ConcreteMollifiers.mass (Fin n → ℝ) volume) atTop
    ConcreteMollifiers.radius ConcreteMollifiers.radius_tendsto
    (ConcreteMollifiers.support_bound (Fin n → ℝ) volume) u

theorem smoothSequence_compact_tendsto {n : ℕ} (u : Space n)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    Tendsto (fun k ↦ compactLift hK
      (ContinuousMap.toLp 2 (haar n) ℂ (smoothSequence n u k)))
      atTop (𝓝 (compactLift hK u)) :=
  compactLift_tendsto hK (smoothSequence_tendsto n u)

theorem smoothSequence_compact_ae {n : ℕ} (u : Space n) (k : ℕ)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    (compactLift hK (ContinuousMap.toLp 2 (haar n) ℂ (smoothSequence n u k)) :
      (Fin n → ℝ) → ℂ)=ᵐ[volume.restrict K]
      PointwiseMollifiers.point volume (ConcreteMollifiers.kernel (Fin n → ℝ) volume k)
        (lift (u : Torus n → ℂ)) :=
  compactLift_convolution_ae (ConcreteMollifiers.smooth (Fin n → ℝ) volume k)
    (ConcreteMollifiers.compact (Fin n → ℝ) volume k) u hK

end ANNS.TorusL2
