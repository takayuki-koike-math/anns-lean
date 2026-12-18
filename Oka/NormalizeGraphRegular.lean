module

public import Oka.NormalizeLinear

/-! Restriction of ambient germs along the graph above the regular locus. -/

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

/-- On the inverse image of the regular locus the added coordinates are
locally analytic functions of the original ones. -/
theorem graph_regular (m : Param A Z u v w.base) (t : Frame A G w.base)
    (e : w ∈ main A) :
    ∃ r : V → V × (I → ℂ), AnalyticAt ℂ r (u w.base) ∧
      coordinates (A := A) u G =ᶠ[𝓝 w] r ∘ u ∘ Branch.base := by
  have s := fun i => (t.weak i).hol e
  choose F hF ef using fun i => (m.represent _).mp (s i)
  refine ⟨fun x => (x,fun i => F i x), analyticAt_id.prod (AnalyticAt.pi hF),?_⟩
  filter_upwards [((continuous_base A).tendsto w).eventually (eventually_all.mpr
    fun i => (s i).near.and (ef i))] with z hz
  exact Prod.ext rfl (funext fun i => (z.eval_hol (hz i).1).trans (hz i).2)

theorem pull_regular (m : Param A Z u v w.base) (t : Frame A G w.base)
    (e : w ∈ main A) {H : V × (I → ℂ) → ℂ} (h : AnalyticAt ℂ H (coordinates u G w)) :
    Hol (functions A) w (H ∘ coordinates u G) := by
  obtain ⟨r,hr,k⟩ := graph_regular m t e
  have i := m.pull (h.comp_of_eq hr k.self_of_nhds.symm)
  apply (hol_base (w := w) i).congr
  exact k.symm.fun_comp H
end Oka.Grauert.Normalize
