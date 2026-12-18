module

public import Oka.NormalizeTopology

/-! Separation of different branches and density of the regular lifts. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}

instance branchT2 [T2Space X] : T2Space (Branch A) := by
  constructor
  intro w z e
  by_cases h : w.base = z.base
  · obtain ⟨f,hf,hv⟩ : ∃ f, Weak A w.base f ∧ w.val f ≠ z.val f := by
      by_contra! t
      exact e (w.ext h t)
    obtain ⟨U,D,hu,hd,hw,hz,t⟩ := t2_separation hv
    refine ⟨tube A f U,tube A f D,open_tube hu,open_tube hd,
      ⟨hf,hw⟩,⟨h ▸ hf,hz⟩,Set.disjoint_left.mpr ?_⟩
    exact fun _ x y => Set.disjoint_left.mp t x.2 y.2
  obtain ⟨U,D,hu,hd,hw,hz,t⟩ := t2_separation h
  exact ⟨Branch.base ⁻¹' U,Branch.base ⁻¹' D,hu.preimage (continuous_base _),
    hd.preimage (continuous_base _),hw,hz,t.preimage _⟩

theorem lift_approaches (a : Atlas A) (w : Branch A) :
    Tendsto (lift a) w.approach (𝓝 w) := by
  apply tends_to_branch
  · simp only [base_lift]
    exact (show Tendsto id w.approach (𝓝 w.base) from
      tendsto_id.mono_left w.to_base)
  intro f h
  apply (w.tends h).congr'
  filter_upwards [w.to_reg,h.near.filter_mono w.to_base] with x hx hf
  exact (lift_val a hx hf).symm

theorem dense_lifts (a : Atlas A) : Dense {w : Branch A | w.base ∈ reg A} := by
  intro w
  apply mem_closure_of_tendsto (lift_approaches a w)
  filter_upwards [w.to_reg] with x hx
  exact (show (lift a x).base ∈ reg A by rwa [base_lift])

theorem continuous_lift (a : Atlas A) (h : p ∈ reg A) : ContinuousAt (lift a) p := by
  apply tends_to_branch
  · simp only [base_lift]
    exact tendsto_id
  intro f hf
  rw [base_lift] at hf
  rw [lift_val a h hf]
  apply (hf.hol h).continuousAt.tendsto.congr'
  filter_upwards [(open_reg A).mem_nhds h,hf.near] with y hy e
  exact (lift_val a hy e).symm
end Oka.Grauert.Normalize
