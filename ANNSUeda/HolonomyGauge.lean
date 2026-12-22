module

public import ANNSUeda.HolonomyPower

/-! # ANNS IV.8.13. Flat gauges give trivial holonomy at every base point. -/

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


open Ueda.Flat
namespace Monodromy

variable {Z J : Type} [TopologicalSpace Z] (V : J → Set Z)
  (hV : ∀ j, IsOpen (V j)) (hc : ∀ x, ∃ j, x ∈ V j) (t : Flat.Cocycle V)

theorem continuous_gauge (u : Cochain V) (hu : coboundary V u = t) :
    Continuous (fun x => (⟨x, u (hc x).choose ⟨x,(hc x).choose_spec⟩⟩ :
      (t.coveringCore V hV hc).TotalSpace)) := by
  let K := t.coveringCore V hV hc
  let s : Z → K.TotalSpace := fun x => ⟨x,u (hc x).choose ⟨x,(hc x).choose_spec⟩⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  let i := (hc x).choose
  let T := K.localTriv i
  have hx : x ∈ V i := (hc x).choose_spec
  have hn : s ⁻¹' T.source ∈ 𝓝 x := (hV i).mem_nhds hx
  apply (T.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hn).mpr
  apply ContinuousAt.congr (f := fun z : Z => (z,(show DiscreteCircle from u i ⟨x,hx⟩)))
    (continuousAt_id.prodMk continuousAt_const)
  have hconst := (IsLocallyConstant.iff_eventually_eq _).mp (u i).isLocallyConstant ⟨x,hx⟩
  rw [nhds_induced] at hconst
  obtain ⟨W,hW,hs⟩ := hconst
  filter_upwards [hW,(hV i).mem_nhds hx] with z hz hzi
  refine Prod.ext rfl ?_
  change (show DiscreteCircle from u i ⟨x,hx⟩) =
    t.discreteCoord V (hc z).choose i z (u (hc z).choose ⟨z,(hc z).choose_spec⟩)
  rw [t.discreteCoord_on V _ i z (hc z).choose_spec hzi,← hu]
  change u i ⟨x,hx⟩ = u i ⟨z,hzi⟩ / _ * (u (hc z).choose _)
  rw [div_mul_cancel]
  exact (show u i ⟨z,hzi⟩ = u i ⟨x,hx⟩ from hs (show (⟨z,hzi⟩ : V i) ∈ _ from hz)).symm

theorem trivial_holonomy (h : Flat.classOf V t = 1) (x : Z) (γ : FundamentalGroup Z x) :
    t.holonomy V hV hc x γ = 1 := by
  obtain ⟨u,hu⟩ := (Flat.classOf_eq_one_iff V t).mp h
  let K := t.coveringCore V hV hc
  let s : C(Z,K.TotalSpace) :=
    ⟨_,continuous_gauge V hV hc t u hu⟩
  let a : DiscreteCircle := (s x).snd
  have he : t.transport V hV hc γ.asHom a = a := by
    obtain ⟨⟨p⟩⟩ := γ
    have he := (t.coveringCore_isCoveringMap V hV hc).monodromy_eq_apply_one
      (γ := p) (e := ⟨s x,rfl⟩) (Γ := s.comp p.toContinuousMap)
      rfl (congrArg s p.source)
    exact congrArg (fun e : K.TotalSpace => (show DiscreteCircle from e.snd))
      (he.trans (congrArg s p.target))
  have hmul := t.transport_mul V hV hc γ.asHom 1 a
  rw [one_mul,he] at hmul
  have ht : t.transport V hV hc γ.asHom 1 = 1 :=
    mul_right_cancel (hmul.symm.trans (one_mul a).symm)
  exact (congrArg discreteCircleEquiv ht).trans (map_one _)

end Monodromy

end
end ANNS.ChapterIV.SmoothCurve
