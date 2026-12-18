module

public import Oka.NormalizeOff

/-! Germ equality and preservation of bounds on a dense subset. -/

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

theorem eq_of_dense (d : Dense E) (h : ContinuousAt f p) (k : ContinuousAt g p)
    (e : f =ᶠ[𝓝[E] p] g) : f p = g p := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (d p)
  exact tendsto_nhds_unique ((h.mono_left nhdsWithin_le_nhds).congr' e)
    (k.mono_left nhdsWithin_le_nhds)

theorem bound_of_dense (d : Dense E) (h : ContinuousAt f p)
    (b : ∀ᶠ y in 𝓝[E] p, ‖f y‖ ≤ C) : ‖f p‖ ≤ C := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (d p)
  exact le_of_tendsto (h.norm.mono_left nhdsWithin_le_nhds) b

theorem regular_frequent (a : Atlas A) (o : IsOpen E) (d : Dense E) :
    Dense (reg A ∩ E) := by
  intro x
  apply mem_closure_iff_frequently.mpr
  intro h
  apply mem_closure_iff_frequently.mp (d x)
  filter_upwards [h.eventually_nhds] with y hy he
  apply mem_closure_iff_frequently.mp (dense_reg a y)
  filter_upwards [o.eventually_mem he,hy] with z hz ht hr
  exact ht ⟨hr,hz⟩
end Oka.Grauert.Normalize
