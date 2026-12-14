module

public import ANNS.ChapterI.EllipticForcedResidual
public import ANNS.ChapterI.EllipticSmoothLimit

/-! # Identifying the weak limit after cutting off smooth approximations in an interior window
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
    {ψ F G : Fin r → ℕ → Chart n → ℂ}
    {σ : ℕ → ℂ}


theorem scaled_L2_null {v : ℕ → L2Chart n} {u : L2Chart n} {f : ℕ → Chart n → ℂ}
    (hv : ∀ t,v t =ᵐ[volume] f t) (ht : Tendsto v atTop (𝓝 u))
    (hs : Tendsto σ atTop (𝓝 0)) : LocallyNull U (scaled σ f) := by
  intro K _ _
  apply Vanishes.of_ae (fun t ↦ σ t • v t)
  · simpa only [zero_smul,norm_zero] using (hs.smul ht).norm
  · intro t
    filter_upwards [hv t,Lp.coeFn_smul (σ t) (v t)] with y hy hz
    rw [hz,Pi.smul_apply,hy,smul_eq_mul,scaled]

theorem smooth_cutoff_limit {v : ℕ → L2Chart n} {u : L2Chart n} {f : ℕ → Chart n → ℂ}
    (hv : ∀ t,v t =ᵐ[volume] f t) (ht : Tendsto v atTop (𝓝 u)) (hf : ∀ t,ContDiff ℝ ∞ (f t))
    {c : Chart n → ℂ} (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c)
    (hd : ControlledDifferences (fun t y ↦ c y * f t y)) :
    ∃ g : Chart n → ℂ,ContDiff ℝ ∞ g ∧ g =ᵐ[volume] fun y ↦ c y * u y := by
  let q := fun t ↦ multiplyCut hc hs (hf t)
  have hm : MemLp (fun y ↦ c y * u y) 2 volume :=
    (hc.continuous.memLp_of_hasCompactSupport (p := ⊤) hs).mul (Lp.memLp u)
  let b := hm.toLp _
  have h0 : Vanishes (tsupport c) (fun t y ↦ f t y - u y) := by
    apply Vanishes.of_ae (fun t ↦ v t - u) (tendsto_iff_norm_sub_tendsto_zero.mp ht)
    intro t
    filter_upwards [hv t,Lp.coeFn_sub (v t) u] with y hy he
    rw [he,Pi.sub_apply,hy]
  have h1 := (h0.mul hs hc.continuous.continuousOn).extend
    (Eventually.of_forall fun _ _ hy ↦ mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _)
  have he : Tendsto (fun t ↦ jet (zeroIndex n) (q t)) atTop (𝓝 b) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply h1.norm_zero
    intro t
    filter_upwards [Lp.coeFn_sub (jet (zeroIndex n) (q t)) b,jet_value (q t),hm.coeFn_toLp]
      with y hy hq hb
    rw [hy,Pi.sub_apply,hq,mul_sub]
    exact congrArg (c y * f t y - ·) hb
  obtain ⟨g,hg,hb⟩ := smooth_limit_of_differences q he hd
  exact ⟨g,hg,hb.trans hm.coeFn_toLp⟩

end ANNS.EllipticLocal
