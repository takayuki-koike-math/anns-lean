module

public import Oka.LerayConvexity
public import Oka.ConvexCompact
public import Oka.AnalyticIntersections

/-! On a nondiscrete Stein space the nonisolated points cannot be confined to a compact set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}

def limitPoints (Y : Type) [TopologicalSpace Y] := {y : Y | ¬IsOpen ({y} : Set Y)}

theorem closed_limitPoints : IsClosed (limitPoints Y) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  intro p h
  exact ⟨{p},singleton_subset_iff.mpr h,not_not.mp h,rfl⟩

theorem clopen {K : Set Y} (h : IsOpen K) (k : IsClosed K) : AnalyticSubset B K := by
  apply analytic_iff_equations.mpr
  intro p
  by_cases hp : p ∈ K
  · apply (EquationsAt.univ B p).congr
    filter_upwards [h.mem_nhds hp] with y hy
    simp [hy]
  apply (EquationsAt.empty B p).congr
  filter_upwards [k.isOpen_compl.mem_nhds hp] with y hy
  exact iff_of_false (notMem_empty y) hy

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (H : IsStein B)
include b H
theorem limit_compact (h : IsCompact (limitPoints Y)) : DiscreteTopology Y := by
  obtain ⟨K,hk,i,_⟩ := exists_compact_between h isOpen_univ (subset_univ _)
  have o : IsOpen K := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    by_cases a : IsOpen ({p} : Set Y)
    · exact mem_of_superset (a.mem_nhds rfl) (singleton_subset_iff.mpr hp)
    exact mem_interior_iff_mem_nhds.mp (i (show p ∈ limitPoints Y from a))
  have f := Convexity.finite_compact b H hk (clopen o hk.isClosed)
  rw [discreteTopology_iff_isOpen_singleton]
  intro p
  by_contra h
  have hp : p ∈ K := interior_subset (i (show p ∈ limitPoints Y from h))
  apply h
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have ex : x = p := hx
  subst x
  filter_upwards [o.mem_nhds hp,finite_isolated f p] with y hy e
  exact e hy

theorem escaping (h : ¬ DiscreteTopology Y) :
    ∃ r : ℕ → Y, Function.Injective r ∧ Remmert.Isolated (range r) ∧
      ∀ n, r n ∈ limitPoints Y := by
  obtain ⟨E,i,k,l,a⟩ := Leray.infinite_discrete closed_limitPoints (mt (limit_compact b H) h)
  have : Infinite E := infinite_coe_iff.mpr a
  let r := Infinite.natEmbedding E
  refine ⟨fun n => (r n).val,Subtype.val_injective.comp r.injective,?_,fun n => i (r n).property⟩
  intro p
  filter_upwards [Leray.isolated_of k l p] with y he
  rintro ⟨n,rfl⟩
  exact he (r n).property
end Oka.Grauert.GlobalZeros
