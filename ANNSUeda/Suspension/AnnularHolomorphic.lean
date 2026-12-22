module

public import ANNSUeda.Suspension.AnnularParameter

/-! # ANNS IV.7. Holomorphicity independently of the choice of logarithm. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}
variable {ε : ℝ} {ζ ξ : ℂ}

theorem toAnn_smooth : ContDiff ℂ ∞ S.toAnn := by
  unfold toAnn cyl
  fun_prop

theorem toAnn_analytic (p : ℂ × ℂ) : AnalyticAt ℂ S.toAnn p := by
  have a : AnalyticAt ℂ (@Prod.fst ℂ ℂ) p := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have b : AnalyticAt ℂ (@Prod.snd ℂ ℂ) p := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  exact (analyticAt_const.mul (a.sub analyticAt_const)).cexp.prod b

theorem log_local {z : ℂ} :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (cyl z) ∧ g (cyl z) = z ∧
      ∀ᶠ u in 𝓝 (cyl z), cyl (g u) = u := by
  have hf : AnalyticAt ℂ cyl z := (analyticAt_const.mul analyticAt_id).cexp
  have hd : deriv cyl z ≠ 0 := (cyl_deriv z).deriv.trans_ne (mul_ne_zero (cyl_nonzero z) scale_ne)
  have ha := hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  let e := ha.toOpenPartialHomeomorph cyl
  have he : z ∈ e.source := ha.mem_toOpenPartialHomeomorph_source
  refine ⟨e.symm,e.analyticAt_symm' he hf ha.hasFDerivAt.fderiv,e.left_inv he,?_⟩
  filter_upwards [e.open_target.mem_nhds (e.map_source he)] with t ht using e.right_inv ht

theorem ann_hol {D : Set ℂ} (h : S.Thin D) (hp : p ∈ D ×ˢ S.f.source) :
    ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ S.annPoint p := by
  obtain ⟨g,hg,he,hu⟩ := log_local (z := logarithm p.1)
  rw [cyl_log (h.nonzero _ hp.1)] at hg he hu
  let l := fun v : ℂ × ℂ => (g v.1 + S.τ,v.2)
  have hl : ContDiffAt ℂ ∞ l p :=
    ((hg.contDiffAt.comp p contDiffAt_fst).add contDiffAt_const).prodMk contDiffAt_snd
  have hp' : l p ∈ S.window := by unfold l; rw [he];exact ⟨h.inside _ hp.1,hp.2⟩
  apply ((S.point_hol hp').comp _ hl.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually hu,hl.continuousAt
    (S.open_window.mem_nhds hp')] with v hv hv'
  have h1 : S.toAnn (l v) = v := by
    unfold toAnn l
    simp only [add_sub_cancel_right,hv,Prod.mk.eta]
  exact (congrArg S.annPoint h1.symm).trans (S.ann_point hv')

end Data

end
end ANNS.ChapterIV.Suspension
