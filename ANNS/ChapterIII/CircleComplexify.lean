module

public import ANNS.ChapterIII.CircleDenjoy
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Local complexification in circle coordinates (ANNS, before (248)) -/

@[expose] public section

open Function Filter Topology Set
open scoped NNReal ENNReal

namespace ANNS.ChapterIII.Dynamics.Collar

noncomputable section

/-- Complexification of a one-variable real power series. -/
theorem extend_real {f : ℝ → ℝ} {x : ℝ} (ha : AnalyticAt ℝ f x) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x:ℂ) ∧ ∀ᶠ t : ℝ in 𝓝 x, F (t:ℂ) = f t := by
  obtain ⟨p,hp⟩ := ha
  let c : ℕ → ℂ := fun n => p.coeff n
  let q := FormalMultilinearSeries.ofScalars ℂ c
  have hq : 0 < q.radius := by
    obtain ⟨C,r,_,hr,hb⟩ := p.le_mul_pow_of_radius_pos hp.radius_pos
    let a : ℝ≥0 := ⟨r⁻¹, by positivity⟩
    have ha' : 0 < (a : ℝ) := inv_pos.mpr hr
    apply lt_of_lt_of_le (ENNReal.coe_pos.mpr (show 0 < a from ha'))
    apply q.le_radius_of_bound C
    intro j
    have he : ‖q j‖ = ‖p j‖ := by
      unfold q c
      rw [FormalMultilinearSeries.ofScalars_norm,Complex.norm_real,
        FormalMultilinearSeries.norm_apply_eq_norm_coef]
    rw [he]
    refine (mul_le_mul_of_nonneg_right (hb j) (pow_nonneg ha'.le j)).trans_eq ?_
    rw [mul_assoc,← mul_pow,show r * a = (1:ℝ) from mul_inv_cancel₀ hr.ne',one_pow,mul_one]
  refine ⟨fun z => q.sum (z - x),?_,?_⟩
  · have hs : AnalyticAt ℂ q.sum 0 := (q.hasFPowerSeriesOnBall hq).analyticAt
    exact (show AnalyticAt ℂ q.sum ((x:ℂ)-x) from by simpa using hs).comp (f := fun z : ℂ => z - x)
      (show AnalyticAt ℂ (fun z => z - (x:ℂ)) x from analyticAt_id.sub analyticAt_const)
  · filter_upwards [hp.eventually_hasSum_sub] with t ht
    have hs := ht.tsum_eq
    rw [← hs, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    unfold q c
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      FormalMultilinearSeries.coeff_ofScalars,FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      smul_eq_mul,smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub]

/-- A real analytic lift in radian coordinates gives a local holomorphic
germ through each point of the circle. -/
theorem local_trace {g : Circle → Circle} {f : ℝ → ℝ}
    (hf : ∀ t, AnalyticAt ℝ f t) (h : ∀ t, Circle.exp (f t) = g (Circle.exp t))
    (z : Circle) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧ ∀ᶠ w : Circle in 𝓝 z, G w = g w := by
  obtain ⟨x,rfl⟩ := Circle.exp_surjective z
  obtain ⟨F,hF,he⟩ := extend_real (hf x)
  let z : ℂ := Circle.exp x
  have hz : z ≠ 0 := Circle.coe_ne_zero _
  let t (w : ℂ) := (x:ℂ) + Complex.log (w/z) / Complex.I
  have ht : AnalyticAt ℂ t z := by
    have hsl : z/z ∈ Complex.slitPlane := by
      rw [div_self hz]
      exact Complex.one_mem_slitPlane
    exact analyticAt_const.add ((analyticAt_clog hsl).comp (f := fun w : ℂ => w/z)
      ((analyticAt_id (𝕜 := ℂ) (z := z)).div_const (c := z))).div_const
  have htz : t z = x := by simp [t,div_self hz]
  let G (w : ℂ) := Complex.exp (F (t w) * Complex.I)
  have hG : AnalyticAt ℂ G z := by
    have hh : AnalyticAt ℂ F (t z) := by rw [htz]; exact hF
    exact analyticAt_cexp.comp ((hh.comp ht).mul analyticAt_const)
  refine ⟨G,hG,?_⟩
  rw [← isLocalHomeomorph_circleExp.map_nhds_eq x, eventually_map]
  have hd : ∀ᶠ y in 𝓝 x, y - x ∈ Ioo (-Real.pi) Real.pi :=
    (continuousAt_id.sub continuousAt_const).eventually
      (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  filter_upwards [he,hd] with y hy hy'
  have ht' : t (Circle.exp y) = y := by
    have he' : (Circle.exp y : ℂ)/z = Complex.exp (((y:ℂ)-x)*Complex.I) := by
      rw [sub_mul,Complex.exp_sub]
      rfl
    have him : (((y:ℂ)-x)*Complex.I).im = y-x := by simp
    unfold t
    rw [he',Complex.log_exp (by rw [him]; exact hy'.1) (by rw [him]; exact hy'.2.le),
      mul_div_cancel_right₀ _ Complex.I_ne_zero]
    ring
  unfold G
  rw [ht',hy,← h]
  rfl

/-- Local real traces agree as complex germs. -/
theorem germ_eq {z : Circle} {G H : ℂ → ℂ}
    (hG : AnalyticAt ℂ G z) (hH : AnalyticAt ℂ H z)
    (he : ∀ᶠ w : Circle in 𝓝 z, G w = H w) : G =ᶠ[𝓝 (z:ℂ)] H := by
  apply (hG.frequently_eq_iff_eventually_eq hH).mp
  obtain ⟨x,rfl⟩ := Circle.exp_surjective z
  let e := isLocalHomeomorph_circleExp.localInverseAt x
  have hx : x ∈ e.target := isLocalHomeomorph_circleExp.self_mem_localInverseAt_target
  have hi : e.target.InjOn Circle.exp := isLocalHomeomorph_circleExp.injOn_localInverseAt_target
  have hc : Continuous (fun y => (Circle.exp y : ℂ)) := continuous_subtypeVal.comp Circle.exp.continuous
  intro hne
  rw [eventually_nhdsWithin_iff] at hne
  have hne' := (hc.tendsto x).eventually hne
  have hw := (Circle.exp.continuous.tendsto x).eventually he
  have hs : ∀ᶠ y in 𝓝 x, y = x := by
    filter_upwards [hne',hw,e.open_target.mem_nhds hx] with y hy hy' hh
    apply hi hh hx
    by_contra hn
    exact hy (fun h => hn (Subtype.ext h)) hy'
  have hv : ∀ᶠ y in 𝓝[≠] x, y = x := hs.filter_mono nhdsWithin_le_nhds
  obtain ⟨_,h₁,h₂⟩ := (hv.and (eventually_mem_nhdsWithin)).exists
  exact h₂ h₁

end
end ANNS.ChapterIII.Dynamics.Collar
