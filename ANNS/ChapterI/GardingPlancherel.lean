module

public import ANNS.ChapterI.GardingIntegralBound

/-! # Frozen Gårding inequality from Plancherel, including the zero-dimensional cases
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
variable {n r m : ℕ} {A : Coefficients n r (2*m)} {x : Chart n}


def frozenEnergy (A : Coefficients n r (2*m)) (x : Chart n) (v : Fin r → Cut n) :=
  (pairing (values v) (frozen A x v)).re

theorem frozen_real_bound (A : Coefficients n r (2*m)) (x : Chart n) (v : Fin r → Cut n)
    (D : ℝ) (u : L2Chart n)
    (h : ∀ᵐ y ∂volume, ‖chartFourier n u y‖^2 ≤
      D * strongValue A x (frequency (directions n) y) (hat v y)) :
    ‖u‖^2 ≤ D * frozenEnergy A x v := by
  let f := fun a ↦ chartFourier n (values v a)
  let g := fun a ↦ chartFourier n (frozen A x v a)
  have hv (a) : f a =ᵐ[volume] (fun y ↦ hat v y a) := fourier_value _
  have hh : ∀ᵐ y ∂volume, ‖chartFourier n u y‖^2 ≤ D * (∑ a,conj (f a y) * g a y).re := by
    filter_upwards [h,ae_all_iff.mpr hv,ae_all_iff.mpr (frozen_fourier A x v)] with y hy h₁ h₂
    unfold g
    simp_rw [h₁,h₂]
    exact hy
  unfold frozenEnergy pairing
  simpa only [f,g,LinearIsometry.norm_map,LinearIsometry.inner_map_map] using
    real_pair_bound D _ f g hh

theorem frozenEnergy_nonneg (hm : 0 < m) (h : StrongAt A x) (v : Fin r → Cut n) :
    0 ≤ frozenEnergy A x v := by
  obtain ⟨D,hD,hd⟩ := strong_bound hm h
  have ht : ‖(0:L2Chart n)‖^2 ≤ D * frozenEnergy A x v := by
    apply frozen_real_bound
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Euclidean n))] with y hy
    rw [map_zero,hy,Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact le_trans (by positivity) (hd _ _)
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans ht) hD

theorem frozen_garding (hm : 0 < m) (h : StrongAt A x) :
    ∃ D : ℝ,0 < D ∧ ∀ (v : Fin r → Cut n) (α : MultiIndex n m) (a : Fin r),
      ‖jet α (v a)‖^2 ≤ D * frozenEnergy A x v := by
  obtain ⟨D,hD,hd⟩ := strong_jet hm h
  refine ⟨D,hD,fun v α a ↦ frozen_real_bound A x v D _ ?_⟩
  filter_upwards [chartFourier_jet_ae α (v a)] with y hy
  rw [hy]
  exact hd _ (hat v y) α a

end ANNS.EllipticLocal
