module

public import ANNSUeda.SurfaceDimension

/-! # ANNS IV.8.13. Smooth curves as reduced, locally irreducible analytic curves. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


theorem dimension (hp : p ∈ C) (hr : IsRegularAt C p) :
    ringKrullDim (↥(HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X)) ⧸
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p) = 1 := by
  obtain ⟨e,he,h,hi,hz⟩ := hr
  let w : X → ℂ := fun q => (e q).2
  have hw : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ w e.source :=
    contDiff_snd.contMDiff.comp_contMDiffOn h
  have hd : deriv (fun t => w (e.symm ((e p).1,t))) (e p).2 ≠ 0 := by
    have ht : ContinuousAt (fun t : ℂ => ((e p).1,t)) (e p).2 :=
      (continuous_const.prodMk continuous_id).continuousAt
    have hv : (fun t => w (e.symm ((e p).1,t))) =ᶠ[𝓝 (e p).2] id := by
      filter_upwards [ht.preimage_mem_nhds (e.open_target.mem_nhds (e.map_source he))] with t ht
      exact congrArg Prod.snd (e.right_inv ht)
    rw [hv.deriv_eq, (hasDerivAt_id (e p).2).deriv]
    exact one_ne_zero
  let I := centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p
  let g := Main.scalarPointGerm _ e.open_source w hw p he
  have hg : g ∈ I := by
    apply (mem_centerStalkIdeal_representative _ _ _ _ w rfl).mpr
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds he)]
      with q hq heq using (hz q heq).mp hq
  have hn : g ≠ 0 :=
    (Ueda.Normalization.transverse_germ_irreducible _ e.open_source w hw p he
      ((hz p he).mp hp) e he hi hd).ne_zero
  let _ : I.IsPrincipal := Ueda.Oka.stalk_principal_of_hypersurface C p hp _ e.open_source he
    w hw (fun q hq => (hz q hq).symm)
  obtain ⟨f,hf⟩ := Submodule.IsPrincipal.principal I
  have hu : ¬ IsUnit f := by
    intro huf
    have hmem : f ∈ I := hf.symm ▸ Submodule.mem_span_singleton_self _
    exact (huf.map (holomorphicValue 𝓘(ℂ, ℂ × ℂ) p (mem_singleton p))).ne_zero
      ((mem_holomorphicVanishingIdeal _ _).mp
        (centerStalkIdeal_le_maximal _ _ _ hp hmem) p (mem_singleton _))
  have hne : f ≠ 0 := by
    intro heq
    rw [show I = ⊥ from hf.trans (Ideal.span_singleton_eq_bot.mpr heq)] at hg
    exact hn hg
  rw [show centerStalkIdeal _ C p = Ideal.span {f} from hf]
  exact principal_dimension f hne hu

/-- Smoothness is the usual regular-point condition in complex dimension two. -/
def Smooth (C : Set X) : Prop := ∀ p ∈ C, IsRegularAt C p

theorem Smooth.reduced (h : Smooth C) (hc : IsClosed C) : ReducedAnalyticCurve C where
  isClosed := hc
  locally_analytic := by
    intro p hp
    obtain ⟨e,he,hh,_,hz⟩ := h p hp
    exact ⟨e.source,e.open_source,he,1,(fun _ x => (e x).2),
      (fun _ => contDiff_snd.contMDiff.comp_contMDiffOn hh),
      fun q hq => by simpa using hz q hq⟩
  dimension_one _ hp := dimension hp (h _ hp)

theorem Smooth.irreducible (h : Smooth C) (hc : IsClosed C) : CurveLocallyIrreducible C :=
  fun q hq => Ueda.Normalization.regular_point_prime C (h.reduced hc) q hq (h q hq)

end
end ANNS.ChapterIV.SmoothCurve
