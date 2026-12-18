module

public import Oka.NormalizeCountable

/-! Density under the branch projection and transfer across an embedding. -/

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
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

/-- Density in a base neighbourhood pulls back across the exceptional fibres. -/
theorem dense_pull (a : Atlas A) {s : Set X}
    (hd : ∀ᶠ x in 𝓝 w.base, x ∈ closure s) :
    w ∈ closure (Branch.base ⁻¹' s) := by
  rw [mem_closure_iff_frequently]
  intro h
  obtain ⟨z,hz,ht,hs⟩ := ((mem_closure_iff_frequently.mp (main_dense a w)).and_eventually
    (h.eventually_nhds.and ((continuous_base A).continuousAt.tendsto.eventually hd))).exists
  have e : Tendsto (lift a) (𝓝 z.base) (𝓝 z) :=
    by
      have e := (continuous_lift a (p := z.base) hz).tendsto
      rwa [regular_unique a hz] at e
  apply mem_closure_iff_frequently.mp hs
  filter_upwards [e.eventually ht] with x hx hx'
  exact hx (show (lift a x).base ∈ s by rw [base_lift]; exact hx')

/-- A local assertion on the source of an embedding holds near the image point
relative to the image. -/
theorem image_near {j : X → Y} {r : Y → Prop} (hj : Topology.IsEmbedding j)
    (h : ∀ᶠ x in 𝓝 p, r (j x)) : ∀ᶠ y in 𝓝 (j p), y ∈ range j → r y := by
  rw [hj.toIsInducing.nhds_eq_comap, eventually_comap] at h
  filter_upwards [h] with y hy e
  obtain ⟨x,rfl⟩ := e
  exact hy x rfl
end Oka.Grauert.Normalize
