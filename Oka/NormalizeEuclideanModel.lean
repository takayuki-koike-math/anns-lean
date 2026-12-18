module

public import Oka.NormalizeStraightening
public import Oka.NormalizeRealize

/-! Replacing a local analytic model by a Euclidean model through holomorphic germ inverses. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
open scoped ENat
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {p : X} {U : Opens X}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {u : X → V} {v : V → X} {a : V}
variable {π : V → W} {σ : W → V}

theorem Model.change [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (m : Model A Z u v p) (h : AnalyticAt ℂ π (u p)) (k : AnalyticAt ℂ σ (π (u p)))
    (l : ∀ᶠ z in 𝓝 (u p), z ∈ Z → σ (π z) = z)
    (t : ∀ᶠ y in 𝓝 (π (u p)), σ y ∈ Z ∧ π (σ y) = y) :
    Model A univ (π ∘ u) (v ∘ σ) p := by
  have i := m.atPoint.cont.tendsto
  have j := h.continuousAt.tendsto.comp i
  filter_upwards [m.near,i.eventually h.eventually_analyticAt,
    i.eventually l.eventually_nhds,j.eventually k.eventually_analyticAt,
    j.eventually t.eventually_nhds] with x n a b c d
  have z := n.atPoint
  have w := b.self_of_nhds z.mem
  have e : Tendsto σ (𝓝 (π (u x))) (𝓝[Z] (u x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [Function.comp_apply,w] using c.continuousAt.tendsto,
      d.mono fun _ r => r.1⟩
  refine ⟨trivial,AnalyticSetAt.full _,a.continuousAt.comp z.cont,?_,?_,?_,?_⟩
  · rw [nhdsWithin_univ]
    exact z.back.comp e
  · exact (congrArg v w).trans z.left
  · rw [nhdsWithin_univ]
    filter_upwards [d,e.eventually z.right] with y hy r
    exact (congrArg π r).trans hy.2
  intro f
  rw [z.represent]
  constructor
  · rintro ⟨g,hg,hf⟩
    refine ⟨g ∘ σ,hg.comp_of_eq c w,?_⟩
    filter_upwards [hf,n,z.cont.eventually b] with y s o r
    exact s.trans (congrArg g (r o.mem).symm)
  rintro ⟨g,hg,hf⟩
  change AnalyticAt ℂ g (π (u x)) at hg
  exact ⟨g ∘ π,hg.comp a,hf⟩

theorem model_of_reg (h : p ∈ reg A) :
    ∃ (r : ℕ) (w : X → Fin r → ℂ) (j : (Fin r → ℂ) → X), Model A univ w j p := by
  obtain ⟨V,_,_,_,Z,u,v,m,t⟩ := h
  obtain ⟨r,π,σ,a,b,c,d⟩ := straightening t
  exact ⟨r,π ∘ u,v ∘ σ,m.change a b c d⟩
end Oka.Grauert.Normalize
