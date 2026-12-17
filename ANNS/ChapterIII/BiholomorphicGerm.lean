module

public import ANNS.ChapterIII.Biholomorphic
public import Oka.LocalImmersion

/-! # ANNS III.1, p.369. Passing from analytic inverse germs to actual open sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

namespace ANNS.ChapterIII.Biholomorphic

open Set Filter ComplexTangent Jacobian
open scoped Topology Classical ContDiff Matrix

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {U : Set E} {V : Set F} {W : Set G} {f : E → F} {g : F → E} {p : E}

theorem shrink [CompleteSpace E] [CompleteSpace F] (ha : AnalyticAt ℂ f p) (hb : AnalyticAt ℂ g (f p))
    (hl : ∀ᶠ z in 𝓝 p, g (f z) = z) (hr : ∀ᶠ w in 𝓝 (f p), f (g w) = w)
    (hU : U ∈ 𝓝 p) (hV : V ∈ 𝓝 (f p)) :
    ∃ D S, p ∈ D ∧ f p ∈ S ∧ D ⊆ U ∧ S ⊆ V ∧ Biholomorphic f g D S := by
  obtain ⟨A,hA,oA,pA⟩ := mem_nhds_iff.mp
    (inter_mem hU (ha.eventually_analyticAt.and hl))
  obtain ⟨B,hB,oB,pB⟩ := mem_nhds_iff.mp
    (inter_mem hV (hb.eventually_analyticAt.and hr))
  have hf : AnalyticOnNhd ℂ f A := fun _ hx ↦ (hA hx).2.1
  have hg : AnalyticOnNhd ℂ g B := fun _ hx ↦ (hB hx).2.1
  have left : LeftInvOn g f A := fun _ hx ↦ (hA hx).2.2
  have right : RightInvOn g f B := fun _ hx ↦ (hB hx).2.2
  refine ⟨A ∩ f ⁻¹' B,B ∩ g ⁻¹' A,⟨pA,pB⟩,⟨pB,?_⟩,fun _ hx ↦ (hA hx.1).1,
    fun _ hx ↦ (hB hx.1).1,hf.continuousOn.isOpen_inter_preimage oA oB,
    hg.continuousOn.isOpen_inter_preimage oB oA,fun _ hx ↦ hf _ hx.1,fun _ hx ↦ hg _ hx.1,
    ?_,?_,fun _ hx ↦ left hx.1,fun _ hx ↦ right hx.1⟩
  · exact mem_preimage.mpr ((left pA).symm ▸ pA)
  · exact fun _ hx ↦ ⟨hx.2,mem_preimage.mpr ((left hx.1).symm ▸ hx.1)⟩
  · exact fun _ hx ↦ ⟨hx.2,mem_preimage.mpr ((right hx.1).symm ▸ hx.1)⟩

theorem local_inverse [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (ha : AnalyticAt ℂ f p) (hd : Function.Bijective (fderiv ℂ f p))
    (hU : U ∈ 𝓝 p) (hV : V ∈ 𝓝 (f p)) :
    ∃ g D S, p ∈ D ∧ f p ∈ S ∧ D ⊆ U ∧ S ⊆ V ∧ Biholomorphic f g D S := by
  obtain ⟨r,hb,hl⟩ := Oka.Stein.inverse_germ ha hd.1
  have hop := ha.hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hd.2)
  have hr : ∀ᶠ w in 𝓝 (f p), f (r w) = w := by
    rw [← hop,Filter.eventually_map]
    exact hl.mono fun _ h ↦ congrArg f h
  exact ⟨r,shrink ha hb hl hr hU hV⟩

end ANNS.ChapterIII.Biholomorphic
