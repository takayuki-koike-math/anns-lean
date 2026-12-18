module

public import Oka.NormalizeFollow

/-! Properness of the projection to the original reduced space, without a global bound on the number of generators. -/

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

theorem bounded_near (h : Weak A p f) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 p, ∀ w : Branch A, w.base = x → ‖w.val f‖ ≤ C := by
  obtain ⟨C,hC,e⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [e.eventually_nhds] with x h w t
  subst x
  exact w.eval_bound ⟨C,hC,h⟩ (eventually_nhdsWithin_iff.mpr (h.mono fun _ a b => (a b).2))

theorem proper (A : Functions X) : IsProperMap (Branch.base (A := A)) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨continuous_base _,?_⟩
  intro F x h
  have j (f : X → ℂ) (hf : Weak A x f) :
      ∃ c : ℂ, Tendsto (fun w => w.val f) (F : Filter (Branch A)) (𝓝 c) := by
    obtain ⟨C,e⟩ := bounded_near hf
    exact bounded_limit F _ ⟨C,(h.eventually e).mono fun w hw => hw w rfl⟩
  have := follow_neBot (F : Filter (Branch A))
  obtain ⟨w,hw,d⟩ := branch_of_limits (follow_le h) (fun f hf => by
    obtain ⟨c,hc⟩ := j f hf
    exact ⟨c,follow_limit h hf hc⟩)
  subst x
  refine ⟨w,rfl,?_⟩
  suffices a : Tendsto id (F : Filter (Branch A)) (𝓝 w) by
    rwa [Filter.Tendsto,Filter.map_id] at a
  apply tends_to_branch h
  intro f hf
  obtain ⟨c,hc⟩ := j f hf
  exact (tendsto_nhds_unique (follow_limit h hf hc) (d f hf)) ▸ hc
end Oka.Grauert.Normalize
