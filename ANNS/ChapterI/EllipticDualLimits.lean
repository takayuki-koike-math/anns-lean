module

public import ANNS.ChapterI.EllipticDualScalar
public import ANNS.ChapterI.EllipticTestFamilies

/-! # Pairing negligible data with bounded tests

The square root of an L² majorant supplies a common scalar weight. The estimates also apply to germs with only local L² control.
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

variable {K U : Set (Chart n)} {F G : ℕ → Chart n → ℂ} {k l : ℕ}

def FamilyBound (K : Set (Chart n)) (G : ℕ → Chart n → ℂ) :=
  ∀ σ : ℕ → ℂ,Tendsto σ atTop (𝓝 0) → Vanishes K (scaled σ G)

theorem TestFamily.value (h : TestFamily k G) (K : Set (Chart n)) : FamilyBound K G := by
  intro σ hs
  obtain ⟨u,hu,ha⟩ := (h.bounds σ hs).value
  exact ⟨u,hu,ha.mono fun _ ht ↦ ht.mono fun x hx _ ↦ hx (mem_univ x)⟩

theorem vanishing_rescale (hf : Vanishes K F) :
    ∃ σ : ℕ → ℂ,Tendsto σ atTop (𝓝 0) ∧ (∀ t,σ t ≠ 0) ∧
      Vanishes K (scaled (fun t ↦ (σ t)⁻¹) F) := by
  obtain ⟨u,hu,he⟩ := hf
  let d := fun t ↦ Real.sqrt ‖u t‖ + stepSize t
  have hd (t) : 0 < d t := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (stepSize_pos t)
  have ht : Tendsto d atTop (𝓝 0) := by simpa [d] using hu.sqrt.add stepSize_zero
  refine ⟨fun t ↦ (d t : ℂ),by simpa using ht.ofReal,
    fun t ↦ Complex.ofReal_ne_zero.mpr (hd t).ne',
    fun t ↦ (d t : ℂ)⁻¹ • u t,?_,?_⟩
  · apply squeeze_zero (fun _ ↦ norm_nonneg _) _ ht
    intro t
    rw [norm_smul,norm_inv,Complex.norm_of_nonneg (hd t).le,inv_mul_le_iff₀ (hd t)]
    unfold d
    nlinarith [Real.sq_sqrt (norm_nonneg (u t)),Real.sqrt_nonneg ‖u t‖,stepSize_pos t]
  · filter_upwards [he] with t ht
    filter_upwards [ht,Lp.coeFn_smul (d t : ℂ)⁻¹ (u t)] with y hy hz hk
    rw [scaled,norm_mul,hz,Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (hy hk) (norm_nonneg _)

theorem Vanishes.pair (hf : Vanishes K F) (hg : FamilyBound K G)
    (hz : ∀ᶠ t in atTop,∀ x ∉ K,F t x = 0 ∨ G t x = 0) :
    Tendsto (fun t ↦ testPair (F t) (G t)) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,hne,u,hu,hu'⟩ := vanishing_rescale hf
  obtain ⟨v,hv,hv'⟩ := hg σ hσ
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (show Tendsto (fun t ↦ ‖u t‖ * ‖v t‖) atTop (𝓝 0) by simpa using hu.mul hv)
  filter_upwards [hu',hv',hz] with t ht hs he
  apply testPair_bound
  filter_upwards [ht,hs] with x hx hy
  by_cases h : x ∈ K
  · have hp := mul_le_mul (hx h) (hy h) (norm_nonneg _) (norm_nonneg _)
    rw [scaled,scaled,norm_mul,norm_mul,norm_inv] at hp
    have hh := norm_ne_zero_iff.mpr (hne t)
    convert hp using 1
    field_simp
  · rcases he x h with h₁|h₁ <;> simp [h₁,mul_nonneg]

end ANNS.EllipticLocal
