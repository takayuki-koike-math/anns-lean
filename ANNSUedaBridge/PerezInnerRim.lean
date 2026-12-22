module

public import ANNSUedaBridge.PerezInnerChange

/-! # The oriented circle map induced by a change of exterior coordinates -/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace ANNS.ChapterIII.Dynamics.Perez

variable {A B : Set ℂ} {u v e : OpenPartialHomeomorph ℂ ℂ}
  {G H : ℂ → ℂ} {r s : ℝ}

namespace RimChange

def map (a : RimChange u e v G r) (z : Circle) : Circle :=
  ⟨G z,mem_sphere_zero_iff_norm.mpr (a.norm z)⟩

theorem continuous (a : RimChange u e v G r) : Continuous a.map := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (a.hol z).continuousAt.comp (f := fun t : Circle => (t:ℂ))
    continuous_subtypeVal.continuousAt

theorem left_inverse (a : RimChange u e v G r) (b : RimChange v e.symm u H s) :
    Function.LeftInverse b.map a.map := by
  intro y
  let p : ℝ → ℂ := fun t => (t:ℂ)*y
  have hp : Tendsto p (𝓝[>] 1) (𝓝 (y:ℂ)) := by
    have hc : Continuous p := by unfold p; fun_prop
    simpa [p] using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  have hm := (a.hol y).continuousAt.tendsto.comp hp
  have hn := (b.hol (a.map y)).continuousAt.tendsto.comp hm
  have he : H ∘ G ∘ p =ᶠ[𝓝[>] (1:ℝ)] p := by
    have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 1, ‖p t‖ < r := hp.norm.eventually
      (gt_mem_nhds ((Circle.norm_coe y).trans_lt a.width))
    have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 1, ‖G (p t)‖ < s := hm.norm.eventually
      (gt_mem_nhds ((a.norm y).trans_lt b.width))
    filter_upwards [self_mem_nhdsWithin,h₁,h₂] with t ht hr hs
    change 1 < t at ht
    have hpt : 1 < ‖p t‖ := by
      simpa [p,norm_mul,abs_of_pos (zero_lt_one.trans ht)] using ht
    obtain ⟨h₃,h₄,h₅,h₆⟩ := a.domain _ hpt hr
    change H (G (p t)) = p t
    rw [b.agrees _ h₆ hs,a.agrees _ hpt hr,v.right_inv h₅,e.left_inv h₄,u.left_inv h₃]
  exact Subtype.ext (tendsto_nhds_unique hn (hp.congr' he.symm))

theorem orientation_side (a : RimChange u e v G r) (y : Circle) :
    ∀ᶠ t : ℝ in 𝓝[>] (1:ℝ), 1 ≤ ‖G ((t:ℂ)*y)‖ := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds a.width)] with t ht hr
  change 1 < t at ht
  have h : ‖(t:ℂ)*y‖ = t := by
    rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans ht)]
  exact (a.domain _ (ht.trans_eq h.symm) (h.trans_lt hr)).2.2.2.le

end RimChange

/-- Two analytic changes of charts on the compact sets give an oriented
real analytic diffeomorphism between their exterior circles. -/
theorem ExteriorHolomorphic.change_homeomorph (hu : ExteriorHolomorphic A u)
    (hv : ExteriorHolomorphic B v) (ha : IsCompact A) (hn : A.Nonempty)
    (hs : A ⊆ e.source) (hi : e '' A = B)
    (he : AnalyticOnNhd ℂ e A) (he' : AnalyticOnNhd ℂ e.symm B) :
    ∃ (η : Circle ≃ₜ Circle) (p : PreservesUnitOrientation η)
      (G H : ℂ → ℂ) (r s : ℝ), Collar.RealAnalytic η p ∧
      Collar.Extends η G ∧ Collar.Extends η.symm H ∧
      RimChange u e v G r ∧ RimChange v e.symm u H s := by
  have hb : IsCompact B := hi ▸ ha.image_of_continuousOn (e.continuousOn.mono hs)
  have hm : B.Nonempty := hi ▸ hn.image e
  have ht : B ⊆ e.symm.source := by
    rw [← hi]
    rintro _ ⟨w,hw,rfl⟩
    exact e.map_source (hs hw)
  have hj : e.symm '' B = A := by
    rw [← hi,image_image]
    exact (image_congr (fun _ hx => e.left_inv (hs hx))).trans (image_id A)
  obtain ⟨G,r,a⟩ := hu.extend_change hv hb hm hs hi he
  obtain ⟨H,s,b⟩ := hv.extend_change hu ha hn ht hj he'
  let η : Circle ≃ₜ Circle := {
    toFun := a.map
    invFun := b.map
    left_inv := a.left_inverse b
    right_inv := b.left_inverse a
    continuous_toFun := a.continuous
    continuous_invFun := b.continuous }
  have hG : Collar.Extends η G := ⟨a.hol,fun _ => rfl⟩
  have hH : Collar.Extends η.symm H := ⟨b.hol,fun _ => rfl⟩
  obtain ⟨p,hp⟩ := Collar.exterior_trace hG hH a.orientation_side
  exact ⟨η,p,G,H,r,s,hp,hG,hH,a,b⟩

/-- The identity exterior chart for the closed unit disk. -/
def diskExteriorChart : OpenPartialHomeomorph ℂ ℂ :=
  OpenPartialHomeomorph.ofSet (closedBall (0 : ℂ) 1)ᶜ isClosed_closedBall.isOpen_compl

theorem diskExteriorChart_holomorphic :
    ExteriorHolomorphic (closedBall (0 : ℂ) 1) diskExteriorChart :=
  ⟨⟨rfl,rfl,tendsto_id,tendsto_id⟩,fun _ _ => analyticAt_id,fun _ _ => analyticAt_id⟩

end ANNS.ChapterIII.Dynamics.Perez
