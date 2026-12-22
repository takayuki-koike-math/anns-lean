module

public import ANNSUedaBridge.PerezAngleLimit
public import ANNSUedaBridge.PerezSubdiscsExterior
public import ANNSUedaBridge.PerezInnerSubdisc

/-! # ANNS III.3.24. Comparison (265) from smaller linearization discs -/

@[expose] public section
noncomputable section
open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez


variable {U : Set ℂ} {θ R : ℝ} {φ : ℂ → ℂ} {f : OpenPartialHomeomorph ℂ ℂ}

/-- External rotation of a filled rotation domain. No smooth boundary
or extension of the full linearizing map to the boundary is assumed. -/
theorem ContactDisc.external_angle (hd : ContactDisc f θ U φ R)
    (hk : SiegelCompactum f (fill (closure (φ '' ball 0 R)))) :
    ExternalAngle f (fill (closure (φ '' ball 0 R))) θ := by
  obtain ⟨M,hm⟩ := hk.compact.isBounded.subset (subset_closure.trans subset_fill) |>.subset_closedBall (0:ℂ)
  obtain ⟨r,K,L,d,hr,_,_,e,eL,ht,hz,hs,hp,hb⟩ :=
    subdisc_exhaustion hd.pos hd.hol.continuousOn hd.inj hd.zero hm
  rw [← eL] at hk ⊢
  let W := f.source ∩ {x | AnalyticAt ℂ f x}
  have ho : IsOpen W := f.open_source.inter (isOpen_analyticAt ℂ f)
  have hv : fill (L : Set ℂ) ⊆ W := fun x hx =>
    ⟨hk.branches.source hx,hk.branches.regular x hx⟩
  have sub (i : ℕ) : (K i : Set ℂ) ⊆ W := by
    rw [e i]
    have sub' : φ '' closedBall 0 (r i) ⊆ (L : Set ℂ) := by
      rw [eL]
      exact (image_mono (closedBall_subset_ball (hr i).2)).trans subset_closure
    exact sub'.trans (subset_fill.trans hv)
  have hw : W ⊆ f.source := inter_subset_left
  have hf : AnalyticOnNhd ℂ f W := fun _ hx => hx.2
  have rot (i : ℕ) := subdisc_rotation hd.hol hd.inj (hr i).1 (hr i).2 (e i)
    ((sub i).trans hw) hd.equation
  have ha (i : ℕ) : ExternalAngle f (K i) θ := by
    obtain ⟨h,a⟩ := subdisc_exterior_of_univalent hd.hol hd.inj hd.zero (hr i).1 (hr i).2
    rw [← e i] at a
    obtain ⟨p,b⟩ := CirclePair.of_exterior a (K i).isCompact (K i).nonempty
      ho (sub i) hw hf (rot i).1
    have q := (rot i).2 h a p b
    obtain ⟨s,t,v⟩ := b
    exact ⟨h,p.map,p.direct,p.inverse,s,p.positive,a,t,p.front,p.back,v,q⟩
  apply external_angle_limit (F := fun _ => f) (β := fun _ => θ) ht hz hs hp hb
    tendsto_const_nhds ha hk ho hv hw hf (fun i => ⟨sub i,hw,hf,(rot i).1⟩)
  intro u hu x _
  exact ⟨univ,univ_mem,Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩

/-- Equation (265) for the contact construction of III.3.24. -/
theorem comparison_265 : Comparison265 := by
  intro f θ U φ R _ _ _ hd hk
  exact hd.external_angle hk

end ANNS.ChapterIII.Dynamics.Perez
