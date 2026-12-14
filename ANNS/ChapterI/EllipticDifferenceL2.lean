module

public import ANNS.ChapterI.EllipticDifferenceProduct
public import ANNS.ChapterI.CompactSchwartzCutoffs

/-! # An exact L² bound for forward differences

The bound is uniform in the step and uses the actual Haar measure on the chart.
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

variable {n : ℕ} {K L U : Set (Chart n)} {F G : ℕ → Chart n → ℂ}

theorem Vanishes.extend (hf : Vanishes K F)
    (hs : ∀ᶠ t in atTop, ∀ x ∉ K,F t x = 0) : Vanishes univ F := by
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨u,hu,?_⟩
  filter_upwards [he,hs] with t ht ht'
  filter_upwards [ht] with x hx _
  by_cases h : x ∈ K
  · exact hx h
  · rw [ht' x h,norm_zero]
    exact norm_nonneg _

theorem Vanishes.norm_zero (hf : Vanishes univ F)
    {u : ℕ → L2Chart n} (he : ∀ t,u t =ᵐ[volume] F t) :
    Tendsto (fun t ↦ ‖u t‖) atTop (𝓝 0) := by
  obtain ⟨v,hv,ha⟩ := hf
  apply squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg _) _ hv
  filter_upwards [ha] with t ht
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [he t,ht] with x hx hy
  rw [hx]
  exact hy (mem_univ _)

theorem jet_value (f : Cut n) :
    jet (zeroIndex n) f =ᵐ[volume] f.val.val :=
  (jet_ae _ _).trans (EventuallyEq.of_eq (partial_zero (Pi.basisFun ℝ (Fin n)) f))

def differenceLp (i : Fin n) (t : ℕ) (u : L2Chart n) :=
  (stepSize t : ℂ)⁻¹ • (shift volume (-stepVector i t) u - u)

theorem differenceLp_ae (i : Fin n) (t : ℕ) {u : L2Chart n}
    (hu : u =ᵐ[volume] F t) : differenceLp i t u =ᵐ[volume] delta i F t := by
  unfold differenceLp
  filter_upwards [Lp.coeFn_smul (stepSize t : ℂ)⁻¹ (shift volume (-stepVector i t) u-u),
    shift_ae_value volume (-stepVector i t) u hu] with x hx hy
  rw [hx,Pi.smul_apply,hy,neg_neg]
  rfl

theorem differenceLp_le (i : Fin n) (t : ℕ) (f : Cut n) :
    ‖differenceLp i t (jet (zeroIndex n) f)‖ ≤
    ‖jet (zeroIndex n) (wordCut [i] f)‖ := by
  let v := jet (zeroIndex n) (wordCut [i] f)
  have ht := stepSize_pos t
  have h := shift_estimate volume _ (stepSize t • v) (jet_value f)
    ((SmoothFields.smooth _ _ f.val).of_le (by simp)) (-stepVector i t) (by
      filter_upwards [Lp.coeFn_smul (stepSize t) v,jet_value (wordCut [i] f)] with x hx hy
      rw [hx,Pi.smul_apply,neg_neg,stepVector,map_smul]
      exact congrArg (stepSize t • ·) hy)
  rw [differenceLp,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ht.le]
  rw [norm_smul,Real.norm_of_nonneg ht.le] at h
  exact (inv_mul_le_iff₀ ht).mpr h

end ANNS.EllipticLocal
