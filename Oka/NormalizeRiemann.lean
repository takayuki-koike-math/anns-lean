module

public import Oka.NormalizeExtendRegular

/-! Unique Riemann extension at normal points of a reduced complex space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {E : Set X} {C : ℝ}

/-- Riemann extension across a nowhere dense analytic set at a normal point. -/
theorem NormalAt.extend (n : NormalAt A p) (a : Atlas A) (hE : AnalyticSubset A E)
    (d : Dense Eᶜ) (h : Off A E p f) :
    ∃ g, Hol A p g ∧ g =ᶠ[𝓝[Eᶜ] p] f := by
  obtain ⟨u,hu,e⟩ := extend_to_regular a hE d h
  obtain ⟨g,hg,t⟩ := n u hu
  obtain ⟨_,_,s⟩ := h
  refine ⟨g,hg,eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [hg.near,s,(eventually_nhdsWithin_iff.mp t).eventually_nhds,
    e.eventually_nhds] with x hx hs ht he i
  apply eq_of_dense (regular_frequent a hE.closed.isOpen_compl d) hx.continuousAt
    (hs i).1.continuousAt
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [ht,he] with y hy hz r using (hy r.1).symm.trans (hz r.1 r.2)

theorem extension_unique (d : Dense Eᶜ) (hf : Hol A p f) (hg : Hol A p g)
    (e : f =ᶠ[𝓝[Eᶜ] p] g) : f =ᶠ[𝓝 p] g := by
  filter_upwards [hf.near,hg.near,(eventually_nhdsWithin_iff.mp e).eventually_nhds] with x k l t
  exact eq_of_dense d k.continuousAt l.continuousAt (eventually_nhdsWithin_iff.mpr t)
end Oka.Grauert.Normalize
