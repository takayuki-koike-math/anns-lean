module

public import ANNS.ChapterIII.CircleExternalConjugacy
public import ANNS.ChapterIII.CircleExteriorTrace
public import ANNS.ChapterIII.CircleRotationHomeomorph

/-! # Changes of exterior coordinates near the circle

For (265), the two compact sets are the closed unit disk and its image
under a linearizing chart. Their exterior maps have different targets.
Estimate the modulus in the second coordinate before applying reflection.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric ANNS.AnnularCauchy
namespace ANNS.ChapterIII.Dynamics.Perez

variable {A B : Set ℂ} {u v e : OpenPartialHomeomorph ℂ ℂ}
  {G H : ℂ → ℂ} {r s : ℝ}

structure RimChange (u e v : OpenPartialHomeomorph ℂ ℂ) (G : ℂ → ℂ) (r : ℝ) : Prop where
  width : 1 < r
  hol : ∀ z : Circle, AnalyticAt ℂ G z
  norm : ∀ z : Circle, ‖G z‖ = 1
  domain : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r →
    z ∈ u.source ∧ u z ∈ e.source ∧ e (u z) ∈ v.target ∧ 1 < ‖G z‖
  agrees : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = v.symm (e (u z))

/-- The change of exterior coordinates approaches the unit circle in modulus,
uniformly in the angle. Neither exterior map needs boundary values. -/
theorem ExteriorHolomorphic.change_collar (hu : ExteriorHolomorphic A u)
    (hv : ExteriorHolomorphic B v) (hb : IsCompact B) (hn : B.Nonempty)
    (hs : A ⊆ e.source) (hi : e '' A = B) (he : AnalyticOnNhd ℂ e A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 1 < r ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r →
      z ∈ u.source ∧ u z ∈ e.source ∧ e (u z) ∈ v.target ∧
      AnalyticAt ℂ (fun w => v.symm (e (u w))) z ∧
      1 < ‖v.symm (e (u z))‖ ∧ ‖v.symm (e (u z))‖ - 1 < ε := by
  obtain ⟨δ,hδ,hb'⟩ := hv.toExterior.lemma_3_21_ii hb hn hε
  let V := {z | AnalyticAt ℂ e z}
  have ho : IsOpen V := isOpen_iff_mem_nhds.mpr
    (fun x hx => (show AnalyticAt ℂ e x from hx).eventually_analyticAt)
  have hsub : A ⊆ (e.source ∩ e ⁻¹' thickening δ B) ∩ V :=
    subset_inter (subset_inter hs (image_subset_iff.mp
      (hi.subset.trans (self_subset_thickening hδ _)))) he
  obtain ⟨r,hr,ht⟩ := hu.toExterior.outer_collar
    ((e.isOpen_inter_preimage isOpen_thickening).inter ho) hsub
  refine ⟨r,hr,fun z hz hz' => ?_⟩
  obtain ⟨⟨hm,hv'⟩,ha⟩ := ht z hz hz'
  have h₁ := hu.toExterior.source_iff.mpr hz
  have hout : e (u z) ∉ B := by
    rw [← hi]
    rintro ⟨w,hw,hw'⟩
    exact hu.toExterior.avoids hz (e.injOn (hs hw) hm hw' ▸ hw)
  have h₂ : e (u z) ∈ v.target := by rw [hv.target]; exact hout
  have h₃ : AnalyticAt ℂ e (u z) := ha
  exact ⟨h₁,hm,h₂,((hv.inverse _ h₂).comp h₃).comp (hu.regular _ h₁),
    hb' _ hout ((mem_thickening_iff_infDist_lt hn).mp hv')⟩

theorem ExteriorHolomorphic.extend_change (hu : ExteriorHolomorphic A u)
    (hv : ExteriorHolomorphic B v) (hb : IsCompact B) (hn : B.Nonempty)
    (hs : A ⊆ e.source) (hi : e '' A = B) (he : AnalyticOnNhd ℂ e A) :
    ∃ (G : ℂ → ℂ) (r : ℝ), RimChange u e v G r := by
  let F : ℂ → ℂ := fun z => v.symm (e (u z))
  obtain ⟨R,hR,hF⟩ := hu.change_collar hv hb hn hs hi he zero_lt_one
  have hm : Reflection.Boundary F R := by
    refine ⟨hR,fun z hz => (hF z hz.1 hz.2).2.2.2.1.differentiableAt.differentiableWithinAt,
      fun z hz => norm_pos_iff.mp (zero_lt_one.trans (hF z hz.1 hz.2).2.2.2.2.1),?_⟩
    intro ε hε
    obtain ⟨r,hr,ht⟩ := hu.change_collar hv hb hn hs hi he hε
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds hr)] with t ht₁ ht₂ w hw
    obtain ⟨_,_,_,_,hp,hb'⟩ := ht w (by rwa [hw]) (by rwa [hw])
    rw [abs_of_pos (sub_pos.mpr hp)]
    exact hb'
  obtain ⟨r,hr,hr',G,hG,hg,hnorm⟩ := hm.extension
  have ht : r⁻¹ < 1 := (inv_lt_one₀ (zero_lt_one.trans hr)).mpr hr
  refine ⟨G,r,hr,fun y => hG y
    ⟨ht.trans_eq (Circle.norm_coe _).symm,(Circle.norm_coe _).trans_lt hr⟩,
    fun y => hnorm y (Circle.norm_coe _),?_,fun z hz hz' =>
      hg (show z ∈ annulus 1 r from ⟨hz,hz'⟩)⟩
  intro z hz hz'
  obtain ⟨h₁,h₂,h₃,_,h₄,_⟩ := hF z hz (hz'.trans hr')
  rw [hg (show z ∈ annulus 1 r from ⟨hz,hz'⟩)]
  exact ⟨h₁,h₂,h₃,h₄⟩

end ANNS.ChapterIII.Dynamics.Perez
