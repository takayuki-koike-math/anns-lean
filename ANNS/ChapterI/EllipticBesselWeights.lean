module

public import ANNS.ChapterI.EllipticChartFourier
public import ANNS.ChapterI.SobolevSmoothRepresentatives

/-! # An L² Fourier criterion for a smooth chart representative

Polynomial moments of every even order imply the Bessel potential criterion. The pullback recovers the original a.e. class with its original measure.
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
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev

open scoped FourierTransform SchwartzMap RealInnerProductSpace
variable {n : ℕ}


open TemperedDistribution

theorem bessel_weight_distribution (k : ℕ) (v : Lp ℂ 2 (volume : Measure (Euclidean n)))
    (h : MemLp (fun y ↦ (((1+‖y‖^2)^k : ℝ) : ℂ) * v y) 2 volume) :
    MemSobolev (2*(k:ℝ)) 2 (Lp.toTemperedDistribution (𝓕⁻ v)) := by
  let a : Euclidean n → ℂ := fun x ↦ ((1+‖x‖^2)^k : ℝ)
  have ha : a.HasTemperateGrowth := by dsimp [a]; fun_prop
  refine memSobolev_iff_exists_smulLeftCLM_fourier.mpr ⟨h.toLp _,?_⟩
  rw [Lp.fourier_toTemperedDistribution_eq,FourierTransform.fourier_fourierInv_eq]
  have he : (fun y : Euclidean n ↦ (((1 + ‖y‖ ^ 2) ^ (2*(k:ℝ) / 2) : ℝ) : ℂ)) = a := by
    funext y
    simp [a]
  rw [he]
  ext φ
  rw [smulLeftCLM_apply_apply,Lp.toTemperedDistribution_apply,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [SchwartzMap.smulLeftCLM_apply_apply ha,hx]
  change a x * φ x * v x = φ x * (a x * v x)
  ring

theorem smooth_chart_of_moments (u : L2Chart n)
    (h : ∀ k : ℕ,MemLp (fun y ↦ (((1+‖y‖^2)^k : ℝ) : ℂ) * chartFourier n u y) 2 volume) :
    ∃ f : Chart n → ℂ, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] u := by
  let hμ := PiLp.volume_preserving_ofLp (Fin n)
  let v := Lp.compMeasurePreserving WithLp.ofLp hμ u
  have hv (k : ℕ) : MemSobolev (k:ℝ) 2 (Lp.toTemperedDistribution v) := by
    have hh := bessel_weight_distribution k (chartFourier n u) (h k)
    change MemSobolev _ _ (Lp.toTemperedDistribution (𝓕⁻ (𝓕 v))) at hh
    rw [FourierTransform.fourierInv_fourier_eq] at hh
    exact hh.mono (by linarith [Nat.cast_nonneg (α := ℝ) k])
  obtain ⟨g,hg,he⟩ := FourierRegularity.lp_all_sobolev_smooth_representative v hv
  refine ⟨(g : Euclidean n → ℂ) ∘ (flatten n).symm,hg.comp (flatten n).symm.contDiff,?_⟩
  exact (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving.ae_eq_comp
    (he.trans (Lp.coeFn_compMeasurePreserving u hμ))

end ANNS.EllipticLocal
