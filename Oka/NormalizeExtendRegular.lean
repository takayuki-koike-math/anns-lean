module

public import Oka.NormalizeDenseValue

/-! Patch Riemann extensions on the regular part without worsening the bound. -/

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

theorem extend_to_regular (a : Atlas A) (hE : AnalyticSubset A E) (d : Dense Eᶜ)
    (h : Off A E p f) :
    ∃ g, Weak A p g ∧ ∀ᶠ x in 𝓝 p, x ∈ reg A → x ∉ E → g x = f x := by
  let P (x : X) := x ∈ reg A ∧ Off A E x f
  choose! g hg he using fun x (hx : P x) => extend_at_regular a hE d hx.1 hx.2
  let b := fun x => g x x
  have near (x : X) (hx : P x) : b =ᶠ[𝓝 x] g x := by
    filter_upwards [(open_reg A).eventually_mem hx.1,hx.2.near,
      (hg x hx).near,(eventually_nhdsWithin_iff.mp (he x hx)).eventually_nhds]
      with y hy hr t e
    have j : P y := ⟨hy,hr⟩
    exact eq_of_dense (f := g y) d (hg y j).continuousAt t.continuousAt
      ((he y j).trans (Filter.EventuallyEq.symm (eventually_nhdsWithin_iff.mpr e)))
  have ho := h.near
  obtain ⟨C,k,t⟩ := h
  refine ⟨b,⟨C,k,?_⟩,?_⟩
  · filter_upwards [ho,t.eventually_nhds] with x hx ht hr
    have i : P x := ⟨hr,hx⟩
    refine ⟨(hg x i).congr (near x i).symm,bound_of_dense (f := g x) d (hg x i).continuousAt ?_⟩
    filter_upwards [he x i,ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y e r hy
    rw [e]
    exact (r hy).2
  filter_upwards [ho] with x hx hr i
  exact (eventually_nhdsWithin_iff.mp (he x ⟨hr,hx⟩)).self_of_nhds i
end Oka.Grauert.Normalize
