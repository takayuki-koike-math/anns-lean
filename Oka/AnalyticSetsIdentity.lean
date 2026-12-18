module

public import Oka.AnalyticSetsUnions

/-! An irreducible closed analytic set is determined by any one of its nonempty open pieces. This applies to arbitrary ambient neighbourhoods. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable {T : Type} {Z L : Set Y}
variable {K F : Set Y} {G P : Set (Set Y)}
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B)

include b

theorem Irreducible.identity (a : AnalyticSubset B E) (r : Irreducible B E)
    (t : AnalyticSubset B Z) (hp : p ∈ E) (h : ∀ᶠ y in 𝓝 p, y ∈ E → y ∈ Z) :
    E ⊆ Z := by
  have i : E ⊆ Z ∪ closure (E \ Z) := sdiff_subset_iff.mp _root_.subset_closure
  refine (r.2 _ _ t (difference b a t) i).resolve_right ?_
  intro k
  apply (mem_closure_iff_frequently.mp (k hp))
  exact h.mono fun _ u v => v.2 (u v.1)

theorem Irreducible.local_closure (a : AnalyticSubset B E) (r : Irreducible B E)
    (hp : p ∈ E) (h : K ∈ 𝓝 p) : closureSet B (E ∩ K) = E := by
  refine Subset.antisymm (closure_le a inter_subset_left) ?_
  exact r.identity b a (analytic_closure b) hp
    ((eventually_mem_set.mpr h).mono fun y hy t => subset_closure B _ ⟨t,hy⟩)

theorem Irreducible.dense (a : AnalyticSubset B E) (r : Irreducible B E)
    (t : AnalyticSubset B Z) (n : ¬ E ⊆ Z) : closure (E \ Z) = E :=
  Subset.antisymm (_root_.closure_minimal sdiff_subset a.closed)
    ((r.2 _ _ t (difference b a t) (sdiff_subset_iff.mp _root_.subset_closure)).resolve_left n)
end Oka.Grauert.AnalyticSets
