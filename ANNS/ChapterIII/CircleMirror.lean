module

public import ANNS.ChapterI.AnnularJump
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Reflection of an exterior annulus with unimodular boundary modulus -/

@[expose] public section
noncomputable section
open Filter Topology Set Metric Complex MeasureTheory ANNS.AnnularCauchy
open scoped ComplexConjugate Real
namespace ANNS.ChapterIII.Dynamics.Reflection

variable {G : ℂ → ℂ} {R r : ℝ} {z : ℂ}

/-- The modulus tends to 1 uniformly on circles. No continuous boundary
values or limit of the argument are assumed. -/
structure Boundary (G : ℂ → ℂ) (R : ℝ) : Prop where
  radius : 1 < R
  hol : DifferentiableOn ℂ G (annulus 1 R)
  nonzero : ∀ w ∈ annulus 1 R, G w ≠ 0
  limit : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 1, ∀ w : ℂ, ‖w‖ = r → |‖G w‖ - 1| < ε

def mirror (G : ℂ → ℂ) (w : ℂ) := (conj (G (conj (w⁻¹))))⁻¹

theorem Boundary.mirror_hol (h : Boundary G R) :
    DifferentiableOn ℂ (mirror G) (annulus R⁻¹ 1) := by
  intro w hw
  have hr : 0 < R := zero_lt_one.trans h.radius
  have hp : 0 < ‖w‖ := (inv_pos.mpr hr).trans hw.1
  have ht : conj (w⁻¹) ∈ annulus 1 R := by
    have ha : R⁻¹ < ‖w‖ := hw.1
    have hb : ‖w‖ < 1 := hw.2
    simp only [annulus,mem_ofPred_eq,norm_conj,norm_inv]
    exact ⟨one_lt_inv₀ hp |>.mpr hb, (inv_lt_comm₀ hp hr).mpr ha⟩
  have hd := h.hol.differentiableAt ((annulus_open _ _).mem_nhds ht)
  have hd' : DifferentiableAt ℂ (fun u => conj (G (conj u))) w⁻¹ := by
    exact differentiableAt_conj_conj_iff.mpr hd
  have hw' : DifferentiableAt ℂ (fun x : ℂ => x⁻¹) w :=
    (show DifferentiableAt ℂ (fun x : ℂ => x) w from differentiableAt_id).inv
      (show (fun x : ℂ => x) w ≠ 0 from norm_pos_iff.mp hp)
  exact ((hd'.comp w hw').inv (by
    change conj (G (conj (w⁻¹))) ≠ 0
    simpa using h.nonzero _ ht)).differentiableWithinAt

theorem mirror_radial (G : ℂ → ℂ) (r t : ℝ) :
    mirror G (circleMap 0 r⁻¹ t) =
      G (circleMap 0 r t) * ((‖G (circleMap 0 r t)‖ ^ 2)⁻¹ : ℝ) := by
  have hu : conj ((circleMap 0 r⁻¹ t)⁻¹) = circleMap 0 r t := by
    rw [circleMap_zero,circleMap_zero,Complex.ofReal_inv,mul_inv,inv_inv,map_mul,conj_ofReal,
      map_inv₀,← Complex.exp_conj,map_mul,conj_ofReal,conj_I,mul_neg,Complex.exp_neg,inv_inv]
  unfold mirror
  rw [hu,Complex.inv_def,starRingEnd_self_apply,normSq_conj,Complex.sq_norm]

def kernel (z : ℂ) (r t : ℝ) := circleMap 0 r t * I * (circleMap 0 r t - z)⁻¹

def density (G : ℂ → ℂ) (z : ℂ) (r t : ℝ) :=
  deriv (circleMap 0 r) t • ((circleMap 0 r t - z)⁻¹ • G (circleMap 0 r t))

def gap (z : ℂ) (r t u : ℝ) :=
  ‖kernel z r t - kernel z r⁻¹ t * ((u^2)⁻¹ : ℝ)‖ * u

theorem gap_eq (G : ℂ → ℂ) (z : ℂ) (r t : ℝ) :
    ‖density G z r t - density (mirror G) z r⁻¹ t‖ = gap z r t ‖G (circleMap 0 r t)‖ := by
  unfold gap kernel density
  rw [mirror_radial,deriv_circleMap,deriv_circleMap,← norm_mul]
  simp only [smul_eq_mul]
  congr 1
  ring


private theorem gap_small (hz : 1 < ‖z‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r u t : ℝ, |r-1| < δ → |u-1| < δ → t ∈ Icc 0 (2*π) →
      gap z r t u < ε := by
  let F (p : (ℝ × ℝ) × ℝ) := gap z p.1.1 p.2 p.1.2
  let U := interior {p | F p < ε}
  have hu : ({((1:ℝ), (1:ℝ))} : Set (ℝ × ℝ)) ×ˢ Icc (0:ℝ) (2*π) ⊆ U := by
    rintro ⟨v,t⟩ ⟨hv,_⟩
    change v = (1,1) at hv
    subst v
    have hn : circleMap 0 1 t - z ≠ 0 := by
      intro e
      have h := norm_circleMap_zero 1 t
      rw [sub_eq_zero.mp e,abs_one] at h
      exact hz.ne' h
    have hc : ContinuousAt F ((1,1),t) := by
      unfold F gap kernel
      simp only [circleMap_zero]
      rw [circleMap_zero] at hn
      fun_prop (disch := simp_all)
    apply mem_interior_iff_mem_nhds.mpr
    exact hc.eventually (gt_mem_nhds (show F ((1,1),t) < ε by simp [F,gap,hε]))
  obtain ⟨V,W,hV,_,hv,hw,ht⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc isOpen_interior hu
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hv (Set.mem_singleton _)))
  refine ⟨δ,hδ,?_⟩
  intro r u t hr hu ht'
  have hru : (r,u) ∈ V := hb (by
    simp only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff]
    exact ⟨hr,hu⟩)
  exact interior_subset (ht (show ((r,u),t) ∈ V ×ˢ W from ⟨hru,hw ht'⟩))

theorem Boundary.cancel (h : Boundary G R) (hz : 1 < ‖z‖) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 1, ∀ t ∈ Icc 0 (2*π),
      ‖density G z r t - density (mirror G) z r⁻¹ t‖ ≤ ε := by
  obtain ⟨δ,hδ,hb⟩ := gap_small hz hε
  filter_upwards [h.limit δ hδ,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (1:ℝ) hδ)] with r hr hr' hd t ht
  change 1 < r at hr'
  rw [gap_eq]
  apply le_of_lt
  apply hb r _ t (by rwa [Metric.mem_ball,Real.dist_eq] at hd) _ ht
  exact hr _ (by rw [norm_circleMap_zero,abs_of_pos (zero_lt_one.trans hr')])

theorem density_integrable (hr : 0 < r) (hf : ContinuousOn G (sphere 0 r))
    (hz : r < ‖z‖) : IntervalIntegrable (density G z r) volume 0 (2*π) := by
  have hi : ContinuousOn (fun u : ℂ => (u-z)⁻¹) (sphere (0 : ℂ) r) :=
    (continuous_id'.sub continuous_const).continuousOn.inv₀ (by
      intro u hu
      apply sub_ne_zero.mpr
      rintro rfl
      exact hz.ne' (mem_sphere_zero_iff_norm.mp hu))
  exact ((hi.smul hf).circleIntegrable hr.le).out


private theorem mirror_radius (hr : r ∈ Ioo 1 R) : r⁻¹ ∈ Ioo R⁻¹ 1 := by
  have hp := zero_lt_one.trans hr.1
  exact ⟨(inv_lt_inv₀ (hp.trans hr.2) hp).mpr hr.2,(inv_lt_one₀ hp).mpr hr.1⟩

/-- The Cauchy integrals on opposite sides agree when the pole is outside
both contours. The two integrands need not have individual boundary limits. -/
theorem Boundary.matching (h : Boundary G R) (ha : r ∈ Ioo 1 R)
    {b : ℝ} (hb : b ∈ Ioo R⁻¹ 1) (hz : r < ‖z‖) :
    cauchy G r z = cauchy (mirror G) b z := by
  let D := cauchy G r z - cauchy (mirror G) b z
  let k := (2 * (Real.pi : ℂ) * I)⁻¹
  have hv := ha.1.trans hz
  have hR := zero_lt_one.trans h.radius
  have hest (ε : ℝ) (he : 0 < ε) : ‖D‖ ≤ ‖k‖ * (ε * |2*π - 0|) := by
    obtain ⟨t,ht,htr,htb⟩ := ((h.cancel hv he).and
      ((show ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t from self_mem_nhdsWithin).and
        (show ∀ᶠ t : ℝ in 𝓝[>] 1, t < r from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha.1)))).exists
    have hp := zero_lt_one.trans htr
    have h₁ : t ∈ Ioo 1 R := ⟨htr,htb.trans ha.2⟩
    have h₂ := mirror_radius h₁
    have heq : D = k * ∫ θ in (0:ℝ)..2*π,
        density G z t θ - density (mirror G) z t⁻¹ θ := by
      rw [intervalIntegral.integral_sub
        (density_integrable hp (circle_continuous h.hol h₁) (htb.trans hz))
        (density_integrable (inv_pos.mpr hp) (circle_continuous h.mirror_hol h₂)
          (h₂.2.trans hv))]
      unfold D
      rw [cauchy_move zero_lt_one h.hol ha h₁ (Or.inr ⟨hz,htb.trans hz⟩),
        cauchy_move (inv_pos.mpr hR) h.mirror_hol hb h₂
          (Or.inr ⟨hb.2.trans hv,h₂.2.trans hv⟩)]
      unfold cauchy
      rw [← mul_sub]
      rfl
    rw [heq,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht'
    rw [Set.uIoc_of_le (by positivity : (0:ℝ) ≤ 2*π)] at ht'
    exact ht t (Ioc_subset_Icc_self ht')
  have hlim : Tendsto (fun ε : ℝ => ‖k‖ * (ε * |2*π - 0|)) (𝓝[>] 0) (𝓝 0) := by
    have hm : Continuous (fun ε : ℝ => ‖k‖ * (ε * |2*π - 0|)) := by fun_prop
    simpa using (hm.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hle : ‖D‖ ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with ε he using hest ε he)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))


/-- The continuation from the exterior annulus via opposite Cauchy contours. -/
def reflected (G : ℂ → ℂ) (r : ℝ) (z : ℂ) :=
  cauchy G r z - cauchy (mirror G) r⁻¹ z

theorem Boundary.agrees (h : Boundary G R) (hr : r ∈ Ioo 1 R) (hz : z ∈ annulus 1 r) :
    reflected G r z = G z := by
  obtain ⟨a,ha,ha'⟩ := exists_between hz.1
  have haR : a ∈ Ioo 1 R := ⟨ha,ha'.trans (hz.2.trans hr.2)⟩
  unfold reflected
  rw [← h.matching haR (mirror_radius hr) ha']
  exact jump zero_lt_one h.hol haR hr ha' hz.2

theorem Boundary.analytic (h : Boundary G R) (hr : r ∈ Ioo 1 R) :
    AnalyticOnNhd ℂ (reflected G r) (annulus r⁻¹ r) := by
  have hp := zero_lt_one.trans hr.1
  have hd : DifferentiableOn ℂ (reflected G r) (annulus r⁻¹ r) := by
    intro z hz
    exact ((cauchy_differentiable hp.le (circle_continuous h.hol hr) hz.2.ne).sub
      (cauchy_differentiable (inv_pos.mpr hp).le (circle_continuous h.mirror_hol
        (mirror_radius hr)) hz.1.ne')).differentiableWithinAt
  exact hd.analyticOnNhd (annulus_open _ _)

theorem Boundary.norm_one (h : Boundary G R) (hr : r ∈ Ioo 1 R) (hz : ‖z‖ = 1) :
    ‖reflected G r z‖ = 1 := by
  have ht := mirror_radius hr
  have ha : z ∈ annulus r⁻¹ r := ⟨ht.2.trans_eq hz.symm,hz.trans_lt hr.1⟩
  have hw : Tendsto (fun t : ℝ => (t:ℂ) * z) (𝓝[>] 1) (𝓝 z) := by
    have hc : Continuous (fun t : ℝ => (t:ℂ)*z) := by fun_prop
    simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  apply tendsto_nhds_unique (((h.analytic hr z ha).continuousAt.norm).tendsto.comp hw)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.limit ε he, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr.1)] with t hu hl ht'
  change 1 < t at hl
  have hnorm : ‖(t:ℂ)*z‖ = t := by
    rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hl)]
  change dist ‖reflected G r ((t:ℂ)*z)‖ 1 < ε
  rw [Real.dist_eq,h.agrees hr (show (t:ℂ)*z ∈ annulus 1 r from
    ⟨hl.trans_eq hnorm.symm,hnorm.trans_lt ht'⟩)]
  exact hu _ hnorm

/-- The extension part of III.3.20. Only a boundary condition on the
modulus is needed, with no assumed extension of the map or its phase. -/
theorem Boundary.extension (h : Boundary G R) :
    ∃ r : ℝ, 1 < r ∧ r < R ∧ ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (annulus r⁻¹ r) ∧
      EqOn H G (annulus 1 r) ∧ ∀ w : ℂ, ‖w‖ = 1 → ‖H w‖ = 1 := by
  obtain ⟨r,h₁,h₂⟩ := exists_between h.radius
  have hr : r ∈ Ioo 1 R := ⟨h₁,h₂⟩
  exact ⟨r,h₁,h₂,reflected G r,h.analytic hr,fun _ hz => h.agrees hr hz,
    fun _ hz => h.norm_one hr hz⟩


end ANNS.ChapterIII.Dynamics.Reflection
