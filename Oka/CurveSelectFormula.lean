module

public import Oka.CurveSelectSlice

/-! An analytic curve germ in any Stein space through a point in the closure of a constructible set and punctured into the set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.CurveSelection
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 121000
open AnalyticSpace AnalyticDimension AnalyticSets Constructible
open scoped ENat Topology
variable {X Y Z W : AnalyticSpace} {E F K S T : Set X} {p : X} {U : Opens X}
variable {d n : ℕ} {f : X ⟶ Y} (H : IsStein X.A)

include H

theorem formula_slice (a : Formula X S) (v : p ∈ closure S) (l : p ∉ S) :
    ∃ C : Set X, AnalyticSubset X.A C ∧ p ∈ C ∧ localDim X.A C p = 1 ∧
      ∀ᶠ x in 𝓝 p, x ∈ C → x ≠ p → x ∈ S := by
  induction a with
  | piece e b => exact slice H e b v l
  | union _ _ j k =>
    rw [closure_union] at v
    rcases v with v | v
    · obtain ⟨C,c,t,f,h⟩ := j v (fun e => l (.inl e))
      refine ⟨C,c,t,f,?_⟩
      filter_upwards [h] with x w m n using .inl (w m n)
    · obtain ⟨C,c,t,f,h⟩ := k v (fun e => l (.inr e))
      refine ⟨C,c,t,f,?_⟩
      filter_upwards [h] with x w m n using .inr (w m n)

theorem constructible_slice (a : OnCompacts X S) (v : p ∈ closure S) (l : p ∉ S) :
    ∃ C : Set X, AnalyticSubset X.A C ∧ p ∈ C ∧ localDim X.A C p = 1 ∧
      ∀ᶠ x in 𝓝 p, x ∈ C → x ≠ p → x ∈ S := by
  obtain ⟨K,c,k⟩ := exists_compact_mem_nhds p
  obtain ⟨T,b,e⟩ := a c
  have d : ∀ᶠ x in 𝓝 p, x ∈ S ↔ x ∈ T :=
    (eventually_mem_set.mpr k).mono e
  obtain ⟨C,r,t,f,h⟩ := formula_slice H b ((Constructible.closure_iff d).mp v)
    (mt d.self_of_nhds.mpr l)
  refine ⟨C,r,t,f,?_⟩
  filter_upwards [h,d] with x w g m n using g.mpr (w m n)
end Oka.Grauert.AnalyticSpace.CurveSelection
