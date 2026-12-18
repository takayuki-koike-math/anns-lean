module

public import Oka.NormalizeOutside

/-! Riemann extension at regular points of an abstract space, with analytic exceptional set. -/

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

/-- A locally bounded holomorphic function away from E. -/
def Off (A : Functions X) (E : Set X) (p : X) (f : X → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 p, x ∉ E → Hol A x f ∧ ‖f x‖ ≤ C

theorem Off.near (h : Off A E p f) : ∀ᶠ x in 𝓝 p, Off A E x f := by
  obtain ⟨C,hC,h⟩ := h
  exact h.eventually_nhds.mono fun _ t => ⟨C,hC,t⟩

theorem Model.off_germ (m : Model A Z u v p) (h : Off A E p f) :
    Third.WeakGerm (outside Z v E) (u p) (f ∘ v) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp (m.atPoint.back.eventually (m.near.and h)),
    eventually_nhdsWithin_iff.mp m.atPoint.right] with z t i hz
  obtain ⟨n,r⟩ := t hz.1
  obtain ⟨s,b⟩ := r hz.2
  refine ⟨?_,b⟩
  have k := n.regular_iff.mp s
  rw [i hz.1] at k
  obtain ⟨g,hg,e⟩ := k
  exact ⟨g,hg,e.mono fun _ he hy => he hy.1⟩

theorem extend_at_regular (a : Atlas A) (hE : AnalyticSubset A E) (d : Dense Eᶜ)
    (hr : p ∈ reg A) (h : Off A E p f) :
    ∃ g, Hol A p g ∧ g =ᶠ[𝓝[Eᶜ] p] f := by
  obtain ⟨_,Z,u,v,m⟩ := exists_model a p
  have hs := m.reg_iff.mp hr
  have t : Third.DensePart (outside Z v E) Z (u p) :=
    ⟨(Third.smooth_near hs).mono fun _ r e => r e.1,m.outside_dense d,m.outside_analytic hE⟩
  obtain ⟨g,hg,e⟩ := t.extend_smooth hs (m.off_germ h)
  refine ⟨_,m.atPoint.pull hg,eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [m,m.atPoint.cont.eventually e] with x hx eq k
  exact (eq ⟨hx.mem,by rw [hx.left]; exact k⟩).trans (congrArg f hx.left)
end Oka.Grauert.Normalize
