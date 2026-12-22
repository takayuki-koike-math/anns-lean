module

public import ANNS.ChapterIII.CircleMirror
public import ANNS.ChapterIII.CircleComplexify

/-! # The reflection identity in the proof of III.3.20 -/

@[expose] public section
noncomputable section
open Filter Topology Set Metric Complex MeasureTheory ANNS.AnnularCauchy
open scoped ComplexConjugate Real
namespace ANNS.ChapterIII.Dynamics.Reflection

variable {G : ℂ → ℂ} {R r : ℝ} {z : ℂ}

private theorem flip_holomorphic (hr : 1 < r) (h : AnalyticOnNhd ℂ G (annulus r⁻¹ r)) :
    AnalyticOnNhd ℂ (fun w : ℂ => conj (G (conj (w⁻¹)))) (annulus r⁻¹ r) := by
  apply DifferentiableOn.analyticOnNhd _ (annulus_open _ _)
  intro w hw
  have hp := zero_lt_one.trans hr
  have hw' := (inv_pos.mpr hp).trans hw.1
  have hq : conj (w⁻¹) ∈ annulus r⁻¹ r := by
    simp only [annulus,mem_ofPred_eq,norm_conj,norm_inv]
    exact ⟨(inv_lt_inv₀ hp hw').mpr hw.2, (inv_lt_comm₀ hw' hp).mpr hw.1⟩
  have hd : DifferentiableAt ℂ (fun v => conj (G (conj v))) w⁻¹ :=
    differentiableAt_conj_conj_iff.mpr (h _ hq).differentiableAt
  have hi : DifferentiableAt ℂ (fun v : ℂ => v⁻¹) w :=
    (show DifferentiableAt ℂ (fun v : ℂ => v) w from differentiableAt_id).inv
      (show (fun v : ℂ => v) w ≠ 0 from norm_pos_iff.mp hw')
  exact (hd.comp w hi).differentiableWithinAt

/-- A map analytic on the whole annulus with unimodular trace satisfies
the reflection identity throughout that annulus. In particular, it cannot
have zeros there. -/
theorem symmetry (hr : 1 < r) (h : AnalyticOnNhd ℂ G (annulus r⁻¹ r))
    (hn : ∀ w : ℂ, ‖w‖ = 1 → ‖G w‖ = 1) (hz : z ∈ annulus r⁻¹ r) :
    G z * conj (G (conj z⁻¹)) = 1 := by
  let F (w : ℂ) := G w * conj (G (conj w⁻¹))
  have H : AnalyticOnNhd ℂ F (annulus r⁻¹ r) := fun w hw =>
    (h w hw).mul (flip_holomorphic hr h w hw)
  have he (w : Circle) : F w = 1 := by
    have hc : conj ((w:ℂ)⁻¹) = w := by
      rw [← Circle.coe_inv,Circle.coe_inv_eq_conj,starRingEnd_self_apply]
    unfold F
    rw [hc,Complex.mul_conj,← Complex.sq_norm,hn _ (Circle.norm_coe w)]
    simp
  have hp := zero_lt_one.trans hr
  have hi := (inv_lt_one₀ hp).mpr hr
  have hm : 0 < ‖z‖ := (inv_pos.mpr hp).trans hz.1
  let u : Circle := ⟨z / (‖z‖:ℂ),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,div_self hm.ne'])⟩
  have hu : (u:ℂ) ∈ annulus r⁻¹ r := by
    unfold annulus
    simp only [mem_ofPred_eq,Circle.norm_coe]
    exact ⟨hi,hr⟩
  have heq : F =ᶠ[𝓝 (u:ℂ)] fun _ => 1 :=
    Collar.germ_eq (z := u) (H u hu) analyticAt_const (Eventually.of_forall he)
  let p : ℝ → ℂ := fun t => (t:ℂ) * u
  let V := p '' Ioo r⁻¹ r
  have hv : V ⊆ annulus r⁻¹ r := by
    rintro _ ⟨t,ht,rfl⟩
    have ht' := (inv_pos.mpr hp).trans ht.1
    have he' : ‖p t‖ = t := by
      rw [show p t = (t:ℂ) * u from rfl,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos ht']
    exact ⟨ht.1.trans_eq he'.symm,he'.trans_lt ht.2⟩
  have hv' : IsPreconnected V := isPreconnected_Ioo.image p (show Continuous p by
    unfold p; fun_prop).continuousOn
  have hu' : (u:ℂ) ∈ V := ⟨1,⟨hi,hr⟩,by simp [p]⟩
  have hz' : z ∈ V := ⟨‖z‖,⟨hz.1,hz.2⟩,by
    change (‖z‖:ℂ) * (z / (‖z‖:ℂ)) = z
    rw [mul_comm,div_mul_cancel₀ _ (by exact_mod_cast hm.ne')]⟩
  exact (H.mono hv).eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) hv' hu' heq hz'

theorem Boundary.inner_agreement (h : Boundary G R) (hr : r ∈ Ioo 1 R)
    (hz : z ∈ annulus r⁻¹ 1) : reflected G r z = mirror G z := by
  have hp := zero_lt_one.trans hr.1
  have hw := (inv_pos.mpr hp).trans hz.1
  have hi : conj z⁻¹ ∈ annulus 1 r := by
    simp only [annulus,mem_ofPred_eq,norm_conj,norm_inv]
    exact ⟨(one_lt_inv₀ hw).mpr hz.2, (inv_lt_comm₀ hw hp).mpr hz.1⟩
  have he := symmetry hr.1 (h.analytic hr) (fun _ he => h.norm_one hr he)
    (show z ∈ annulus r⁻¹ r from ⟨hz.1,hz.2.trans hr.1⟩)
  rw [h.agrees hr hi] at he
  exact eq_inv_of_mul_eq_one_left he

end ANNS.ChapterIII.Dynamics.Reflection
