module

public import ANNS.ChapterIII.CircleMirror
public import ANNS.ChapterIII.CircleUnivalent
public import ANNS.ChapterIII.PerezExteriorComposition

/-! # III.3.20. The external circle homeomorphism and its two extensions

The exterior coordinate need not be continuous at the boundary of the compactum.
We first continue each conjugate separately, and then take radial limits of the
composition identities to get a circle homeomorphism.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric ANNS.AnnularCauchy

namespace ANNS.ChapterIII.Dynamics.Perez

variable {K : Set ℂ} {f h : OpenPartialHomeomorph ℂ ℂ} {G H : ℂ → ℂ} {r s : ℝ}

structure Rim (h f : OpenPartialHomeomorph ℂ ℂ) (G : ℂ → ℂ) (r : ℝ) : Prop where
  width : 1 < r
  hol : ∀ y : Circle, AnalyticAt ℂ G y
  norm : ∀ y : Circle, ‖G y‖ = 1
  domain : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r →
    z ∈ h.source ∧ h z ∈ f.source ∧ f (h z) ∈ h.target ∧ 1 < ‖G z‖
  agrees : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z))

/-- The one-sided epsilon estimate of III.3.21 gives the only boundary
condition needed for reflection, on each branch separately. -/
theorem ExteriorHolomorphic.extend_branch (hh : ExteriorHolomorphic K h)
    (hk : IsCompact K) (hn : K.Nonempty) (hs : K ⊆ f.source)
    (hi : f '' K = K) (hf : AnalyticOnNhd ℂ f K) :
    ∃ (G : ℂ → ℂ) (r : ℝ), Rim h f G r := by
  let F : ℂ → ℂ := fun z => h.symm (f (h z))
  obtain ⟨R,hR,hF⟩ := hh.analytic_annulus hs hi hf
  have hm : Reflection.Boundary F R := by
    refine ⟨hR,fun z hz => (hF z hz.1 hz.2).1.differentiableAt.differentiableWithinAt,
      fun z hz => norm_pos_iff.mp (zero_lt_one.trans (hF z hz.1 hz.2).2),?_⟩
    intro ε he
    obtain ⟨r,hr,ht⟩ := hh.toExterior.lemma_3_21_iii hk hn hs hi he
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds hr)] with t ht₁ ht₂ w hw
    obtain ⟨_,_,_,hp,hb⟩ := ht w (by rwa [hw]) (by rwa [hw])
    rw [abs_of_pos (sub_pos.mpr hp)]
    exact hb
  obtain ⟨r,hr,_,G,hG,he,hu⟩ := hm.extension
  obtain ⟨s,hs',hb⟩ := hh.toExterior.lemma_3_21_iii hk hn hs hi zero_lt_one
  have ht : r⁻¹ < 1 := (inv_lt_one₀ (zero_lt_one.trans hr)).mpr hr
  refine ⟨G,min r s,lt_min hr hs',fun y => hG y
    ⟨ht.trans_eq (Circle.norm_coe _).symm,(Circle.norm_coe _).trans_lt hr⟩,
    fun y => hu y (Circle.norm_coe _),?_,?_⟩
  · intro z hz hz'
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hb z hz (lt_min_iff.mp hz').2
    rw [he (show z ∈ annulus 1 r from ⟨hz,(lt_min_iff.mp hz').1⟩)]
    exact ⟨h₁,h₂,h₃,h₄⟩
  · exact fun z hz hz' => he (show z ∈ annulus 1 r from ⟨hz,(lt_min_iff.mp hz').1⟩)

def Rim.map (a : Rim h f G r) (z : Circle) : Circle :=
  ⟨G z,mem_sphere_zero_iff_norm.mpr (a.norm z)⟩

theorem Rim.continuous (a : Rim h f G r) : Continuous a.map := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (a.hol z).continuousAt.comp (f := fun t : Circle => (t:ℂ))
    continuous_subtypeVal.continuousAt

theorem Rim.left_inverse (a : Rim h f G r) (b : Rim h f.symm H s) :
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
    rw [b.agrees _ h₆ hs,a.agrees _ hpt hr,h.right_inv h₅,f.left_inv h₄,h.left_inv h₃]
  exact Subtype.ext (tendsto_nhds_unique hn (hp.congr' he.symm))

/-- The extension and homeomorphism assertions in III.3.20. No fixed point
of the original map, and no finite boundary values of h, are needed. -/
theorem ExteriorHolomorphic.extend_both (hh : ExteriorHolomorphic K h)
    (hk : IsCompact K) (hn : K.Nonempty) (hs : K ⊆ f.source) (hi : f '' K = K)
    (hf : AnalyticOnNhd ℂ f K) (hf' : AnalyticOnNhd ℂ f.symm K) :
    ∃ (g : Circle ≃ₜ Circle) (G H : ℂ → ℂ) (r : ℝ), 1 < r ∧
      Collar.Extends g G ∧ Collar.Extends g.symm H ∧
      (∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z))) ∧
      (∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → H z = h.symm (f.symm (h z))) := by
  have ht : K ⊆ f.symm.source := by
    intro w hw
    rw [← hi] at hw
    obtain ⟨z,hz,rfl⟩ := hw
    exact f.map_source (hs hz)
  have hj : f.symm '' K = K := by
    calc
      f.symm '' K = f.symm '' (f '' K) := by rw [hi]
      _ = K := by
        rw [image_image]
        exact (image_congr (fun _ hx => f.left_inv (hs hx))).trans (image_id K)
  obtain ⟨G,r,a⟩ := hh.extend_branch hk hn hs hi hf
  obtain ⟨H,s,b⟩ := hh.extend_branch hk hn ht hj hf'
  let g : Circle ≃ₜ Circle := {
    toFun := a.map
    invFun := b.map
    left_inv := a.left_inverse b
    right_inv := b.left_inverse a
    continuous_toFun := a.continuous
    continuous_invFun := b.continuous }
  exact ⟨g,G,H,min r s,lt_min a.width b.width,⟨a.hol,fun _ => rfl⟩,⟨b.hol,fun _ => rfl⟩,
    fun z hz ht => a.agrees z hz (lt_min_iff.mp ht).1,
    fun z hz ht => b.agrees z hz (lt_min_iff.mp ht).2⟩

end ANNS.ChapterIII.Dynamics.Perez
