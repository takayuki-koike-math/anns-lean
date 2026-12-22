module

public import ANNS.ChapterIII.UedaFrameSigns

/-! # ANNS V.4.6. Levi forms with moving arguments -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open Filter Set Wirtinger Levi
open scoped Topology ContDiff ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} {s χ : E → ℝ} {t ε : ℝ}
variable {l : Filter E} {u v : E → E} {u₀ v₀ : E}
open Complex (I)

theorem apply_limit {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → E →L[ℝ] F} {a : E →L[ℝ] F} (hg : Tendsto g l (𝓝 a))
    (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun y => g y (u y)) l (𝓝 (a u₀)) := by
  have hc : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto _).comp (hg.prodMk_nhds hu)

theorem d_limit (hf : ContDiffAt ℝ 2 f x) (hx : l ≤ 𝓝 x)
    (hu : Tendsto u l (𝓝 u₀)) : Tendsto (fun y => D f y (u y)) l (𝓝 (D f x u₀)) := by
  have hd : Tendsto (fderiv ℝ f) l (𝓝 (fderiv ℝ f x)) := (hf.fderiv_right (m := 1) (by norm_num)).continuousAt.tendsto.mono_left hx
  unfold D
  exact ((apply_limit hd hu).sub ((apply_limit hd (hu.const_smul I)).const_mul I)).div_const _

theorem db_limit (hf : ContDiffAt ℝ 2 f x) (hx : l ≤ 𝓝 x)
    (hu : Tendsto u l (𝓝 u₀)) : Tendsto (fun y => Db f y (u y)) l (𝓝 (Db f x u₀)) := by
  have hd : Tendsto (fderiv ℝ f) l (𝓝 (fderiv ℝ f x)) := (hf.fderiv_right (m := 1) (by norm_num)).continuousAt.tendsto.mono_left hx
  unfold Db
  exact ((apply_limit hd hu).add ((apply_limit hd (hu.const_smul I)).const_mul I)).div_const _

theorem second_limit (hf : ContDiffAt ℝ 2 f x) (hx : l ≤ 𝓝 x)
    (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun y => second f y (u y) (v y)) l (𝓝 (second f x u₀ v₀)) := by
  have hd : Tendsto (fderiv ℝ (fderiv ℝ f)) l (𝓝 (fderiv ℝ (fderiv ℝ f) x)) := ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)).continuousAt.tendsto.mono_left hx
  exact apply_limit (apply_limit hd hu) hv

theorem levi_limit (hf : ContDiffAt ℝ 2 f x) (hx : l ≤ 𝓝 x)
    (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun y => levi f y (u y) (v y)) l (𝓝 (levi f x u₀ v₀)) := by
  rw [levi_formula hf]
  refine Tendsto.congr' ?_ (((second_limit hf hx hu hv).add
    (second_limit hf hx (hu.const_smul I) (hv.const_smul I))).add
    (((second_limit hf hx hu (hv.const_smul I)).sub
      (second_limit hf hx (hu.const_smul I) hv)).const_mul I) |>.div_const _)
  filter_upwards [(c2_near hf).filter_mono hx] with y hy
  exact (levi_formula hy _ _).symm

theorem levi_zero_left (f : E → ℂ) (x v : E) : levi f x 0 v = 0 := by
  simp [levi,D]

end ANNS.ChapterIII.UedaLevi
