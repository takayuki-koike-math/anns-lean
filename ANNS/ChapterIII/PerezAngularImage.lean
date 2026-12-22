module

public import ANNS.ChapterIII.PerezRadialPath

/-! # ANNS III.3.30. Mapping a radius into a non-tangential approach region -/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {G H : ℂ → ℂ} {y w : Circle}

/-- Apply the inverse Lipschitz estimate to a point and its projection on
the unit circle. This bounds the distance to the circle *from below* on
the image, which is needed in addition to the forward Lipschitz bound. -/
theorem radial_image_angular (hg : AnalyticAt ℂ G y) (hh : AnalyticAt ℂ H w)
    (he : G y = w) (hinv : ∀ᶠ z in 𝓝 (y : ℂ), H (G z) = z)
    (hc : ∀ z : Circle, ‖H z‖ = 1) (ho : ∀ᶠ i in atTop, 1 < ‖G (radial y i)‖) :
    Angular w (fun i => G (radial y i)) := by
  obtain ⟨A,S,hS,ha⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨B,T,hT,hb⟩ := hh.hasStrictFDerivAt.exists_lipschitzOnWith
  have hu := (radial_angular y).1
  have hv : Tendsto (fun i => G (radial y i)) atTop (𝓝 (w : ℂ)) := by
    rw [← he]
    exact hg.continuousAt.tendsto.comp hu
  refine ⟨hv,(A:ℝ)*B+2,by have := mul_nonneg A.coe_nonneg B.coe_nonneg;linarith,?_⟩
  filter_upwards [hu hS,hv hT,(tendsto_project hv) hT,hu.eventually hinv,ho]
    with i hs ht hp h₁ h₂
  refine ⟨h₂,?_⟩
  have hh' := hb.dist_le_mul _ ht _ hp
  rw [h₁,project_dist h₂] at hh'
  have hnorm : ‖H (project (G (radial y i)))‖ = 1 :=
    hc ⟨_,mem_sphere_zero_iff_norm.mpr (project_norm h₂)⟩
  have hdis := norm_sub_norm_le (radial y i) (H (project (G (radial y i))))
  rw [hnorm,← dist_eq_norm] at hdis
  have h₃ := ha.dist_le_mul _ hs _ (mem_of_mem_nhds hS)
  rw [he,radial_eq] at h₃
  refine h₃.trans ((mul_le_mul_of_nonneg_left (hdis.trans hh') A.coe_nonneg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num))
    (sub_nonneg.mpr h₂.le)

/-- Given the two analytic extensions from III.3.20, the conjugacy equation
and approach from the exterior hold eventually on every radius. -/
theorem radial_exterior {K : Set ℂ} {h f : OpenPartialHomeomorph ℂ ℂ}
    (hh : Exterior K h) (hk : IsCompact K) (hn : K.Nonempty)
    (hs : K ⊆ f.source) (hi : f '' K = K) {r : ℝ} (hr : 1 < r)
    (he : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z))) (y : Circle) :
    ∀ᶠ i in atTop, 1 < ‖G (radial y i)‖ ∧ h (G (radial y i)) = f (h (radial y i)) := by
  obtain ⟨s,hsp,ht⟩ := hh.lemma_3_21_iii hk hn hs hi zero_lt_one
  have hv := (radial_angular y).1.norm
  rw [Circle.norm_coe] at hv
  filter_upwards [hv.eventually (gt_mem_nhds hr),hv.eventually (gt_mem_nhds hsp)]
    with i hri hsi
  have h₁ : 1 < ‖radial y i‖ := by rw [norm_radial];exact radius_lt i
  obtain ⟨_,_,h₂,h₃,_⟩ := ht _ h₁ hsi
  rw [he _ h₁ hri]
  exact ⟨h₃,h.right_inv h₂⟩

end ANNS.ChapterIII.Dynamics.Perez