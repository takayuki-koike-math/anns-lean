module

public import ANNS.ChapterI.EllipticWeakIntegrals

/-! # Uniform control of the Hilbert test energy from the local metric formula
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

variable {U K : Set (Chart n)}
    {H : Fin r → FullIndex n r m → ℕ → Chart n → ℂ}
    {ψ F : Fin r → ℕ → Chart n → ℂ}


def energyTest (M : Chart n → Fin r → Fin r → ℂ)
    (F : Fin r → ℕ → Chart n → ℂ) (t : ℕ) :=
  ∑ a,testPair (weightedData M F a t) (F a t)

theorem scaled_energy {M : Chart n → Fin r → Fin r → ℂ} (hM : FrameWeight U M)
    (hA : ∀ z a b,ContDiffOn ℝ ∞ (fun y ↦ A z y a b) U)
    (ht : InteriorTests U m ψ) {σ : ℕ → ℂ} (hs : Tendsto σ atTop (𝓝 0)) :
    Tendsto (fun t ↦ conj (σ t) * energyTest M (operatorFamily A ψ) t) atTop (𝓝 0) := by
  obtain ⟨hb,L,hL,hl,he⟩ := ht
  let G := operatorFamily A ψ
  have ht (a : Fin r) : Tendsto (fun t ↦
      testPair (scaled σ (weightedData M G a) t) (G a t)) atTop (𝓝 0) := by
    have hv := hM.action_null (F := G) (fun b ↦ operatorFamily_bound hA hb b hs) a L hL hl
    refine hv.pair (fun τ hτ ↦ operatorFamily_bound hA hb a hτ L hL hl) ?_
    filter_upwards [he] with t hh y hy
    exact Or.inr (operatorFamily_support A hh a y hy)
  have h := tendsto_finsetSum Finset.univ fun a _ ↦ ht a
  simp only [Finset.sum_const_zero] at h
  refine h.congr' (Eventually.of_forall fun t ↦ ?_)
  simp only [energyTest,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ testPair_scalar _ _ _

theorem null_against_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v u : ℕ → E} (hv : Tendsto v atTop (𝓝 0))
    (hu : ∀ σ : ℕ → ℂ,Tendsto σ atTop (𝓝 0) →
      Tendsto (fun t ↦ conj (σ t) * inner ℂ (u t) (u t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ inner ℂ (v t) (u t)) atTop (𝓝 0) := by
  have hσ : Tendsto (fun t ↦ ((‖v t‖^2:ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa using (hv.norm.pow 2).ofReal
  have h₁ := (hu _ hσ).norm.sqrt
  have h₂ : Tendsto (fun t ↦ ‖v t‖ * ‖u t‖) atTop (𝓝 0) := by
    rw [norm_zero,Real.sqrt_zero] at h₁
    refine h₁.congr' (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul,Complex.norm_conj,Complex.norm_of_nonneg (by positivity),
      inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),← mul_pow,Real.sqrt_sq (by positivity)]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ norm_inner_le_norm _ _) h₂)

end ANNS.EllipticLocal
