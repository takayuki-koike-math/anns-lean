module

public import ANNS.ChapterIII.RiemannMapFamily
public import ANNS.ChapterIII.RiemannMapSquare
public import ANNS.ChapterIII.RiemannMapSeparation

/-! # ANNS III.2.176. A normalized injection of a proper simply connected domain into the disk. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

theorem avoid_ball (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hi : InjOn f U)
    (ha : a ∈ U) (hne : ∀ x ∈ U,f x ≠ 0) (he : InjOn (fun x => (f x)^2) U) :
    ∃ r > 0,∀ x ∈ U,r < ‖f x + f a‖ := by
  have h : f '' U ∈ 𝓝 (f a) :=
    open_map ho hf hi ha (image_mem_map (ho.mem_nhds ha))
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp h
  refine ⟨r,hr,fun x hx => lt_of_not_ge fun hh => ?_⟩
  have hm : -f x ∈ closedBall (f a) r := by
    rw [mem_closedBall,dist_eq_norm,neg_sub_left,norm_neg,add_comm]
    exact hh
  obtain ⟨y,hy,hxy⟩ := hb hm
  have e := he hy hx (by simp only [hxy,neg_sq])
  rw [e] at hxy
  apply hne x hx
  have hd : 2 * f x = 0 := by linear_combination hxy
  exact (mul_eq_zero.mp hd).resolve_left two_ne_zero

theorem start (ho : IsOpen U) (hs : IsSimplyConnected U) (ht : U ≠ univ)
    (ha : a ∈ U) : ∃ f,Candidate U a f := by
  obtain ⟨v,hv⟩ := Set.nonempty_compl.mpr ht
  have hi : InjOn (fun x => x - v) U :=
    fun _ _ _ _ e => sub_left_injective e
  have h₀ : 0 ∉ (fun x => x - v) '' U := by
    rintro ⟨x,hx,e⟩
    exact hv ((sub_eq_zero.mp e) ▸ hx)
  obtain ⟨f,hf,hj,he⟩ := univalent_root ho hs (fun _ _ => analyticAt_id.sub analyticAt_const) hi h₀
  have hn (x : ℂ) (hx : x ∈ U) : f x ≠ 0 := by
    intro e
    exact h₀ ⟨x,hx,(he x).symm.trans (by rw [e];norm_num)⟩
  obtain ⟨r,hr,hd⟩ := avoid_ball ho hf hj ha hn (fun x hx y hy e =>
    hi hx hy ((he x).symm.trans (e.trans (he y))))
  let g := fun x => (r:ℂ) / (f x + f a)
  have hn' (x : ℂ) (hx : x ∈ U) := norm_pos_iff.mp (hr.trans (hd x hx))
  have hg : AnalyticOnNhd ℂ g U :=
    fun x hx => analyticAt_const.div ((hf x hx).add analyticAt_const) (hn' x hx)
  have hm : MapsTo g U unit := by
    intro x hx
    unfold g
    rw [inside,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,
      div_lt_one (hr.trans (hd x hx))]
    exact hd x hx
  have hi' : InjOn g U := by
    intro x hx y hy e
    have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    unfold g at e
    rw [div_eq_mul_inv,div_eq_mul_inv] at e
    exact hj hx hy (add_right_cancel (inv_injective (mul_left_cancel₀ hr' e)))
  exact ⟨_,normalize ha hg hm hi'⟩

end ANNS.ChapterIII.Uniformization
