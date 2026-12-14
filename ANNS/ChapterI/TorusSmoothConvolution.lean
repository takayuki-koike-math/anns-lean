module

public import ANNS.ChapterI.TorusCompactL2
public import ANNS.ChapterI.PointwiseMollifiers

/-! # Actual smooth periodic convolution and descent to the torus

For arbitrary torus L2 data, a compact smooth Euclidean kernel gives an
actual smooth periodic function on the cover and a continuous function on
the quotient. The function is the ordinary pointwise convolution integral.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped ENNReal ContDiff Convolution

namespace ANNS.TorusL2

def quotientHom (n : ℕ) : (Fin n → ℝ) →+ Torus n where
  toFun := quotientMap n
  map_zero' := rfl
  map_add' _ _ := rfl

theorem quotient_surjective (n : ℕ) : Surjective (quotientMap n) := by
  intro y
  choose x hx using fun i ↦ QuotientAddGroup.mk_surjective (y i)
  exact ⟨x,funext hx⟩

theorem quotient_isOpenMap (n : ℕ) : IsOpenMap (quotientMap n) :=
  IsOpenMap.piMap (fun _ ↦ QuotientAddGroup.isOpenMap_coe)
    (Eventually.of_forall (fun _ ↦ QuotientAddGroup.mk_surjective))

theorem quotient_isQuotientMap (n : ℕ) : IsQuotientMap (quotientMap n) :=
  (quotient_isOpenMap n).isQuotientMap (quotientMap_continuous n) (quotient_surjective n)

def convolution {n : ℕ} (θ : (Fin n → ℝ) → ℝ) (f : Torus n → ℂ) (t : Torus n) : ℂ :=
  ∫ y,θ y • f (t-quotientMap n y)

theorem convolution_lift {n : ℕ} (θ : (Fin n → ℝ) → ℝ) (f : Torus n → ℂ) :
    lift (convolution θ f)=PointwiseMollifiers.point volume θ (lift f) := by
  funext x
  rfl

theorem convolution_lift_smooth {n : ℕ} {θ : (Fin n → ℝ) → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ)
    {f : Torus n → ℂ} (hf : MemLp f 2 (haar n)) :
    ContDiff ℝ ∞ (lift (convolution θ f)) := by
  rw [convolution_lift]
  exact hs.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hc
    (lift_locallyIntegrable hf (by norm_num))

theorem convolution_continuous {n : ℕ} {θ : (Fin n → ℝ) → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ)
    {f : Torus n → ℂ} (hf : MemLp f 2 (haar n)) : Continuous (convolution θ f) :=
  (quotient_isQuotientMap n).continuous_iff.mpr (convolution_lift_smooth hc hs hf).continuous

def convolutionCM {n : ℕ} {θ : (Fin n → ℝ) → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u : Space n) : C(Torus n,ℂ) :=
  ⟨convolution θ u,convolution_continuous hc hs (Lp.memLp u)⟩

end ANNS.TorusL2
