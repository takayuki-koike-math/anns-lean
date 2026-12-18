module

public import Oka.AnalyticDimensionThrough
public import Oka.AnalyticSetsDense

/-! A dense subset of an analytic set meets each irreducible component densely, also along the intersections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {d n : ℕ}

theorem dense_on_component (a : Atlas A) (h : AnalyticSubset A E)
    (g : closure (E ∩ K) = E) (c : F ∈ components A E) :
    closure (F ∩ K) = F := by
  let Z := ⋃₀ (components A E \ {F})
  have t : IsClosed Z := (subfamily a h (G := components A E \ {F}) sdiff_subset).closed
  apply Subset.antisymm (closure_minimal inter_subset_left c.1.1.closed)
  have b : E ∩ K ⊆ (F ∩ K) ∪ Z := by
    rintro x ⟨hx,k⟩
    rw [← cover a h] at hx
    obtain ⟨L,i,w⟩ := hx
    by_cases e : L = F
    · exact Or.inl ⟨e ▸ w,k⟩
    exact Or.inr ⟨L,⟨i,e⟩,w⟩
  have u := _root_.closure_mono b
  rw [g,closure_union,t.closure_eq] at u
  have d : F \ Z ⊆ closure (F ∩ K) :=
    fun _ l => (u (c.1.2.2 l.1)).resolve_right l.2
  exact (AnalyticSets.dense a h c).symm.subset.trans (closure_minimal d isClosed_closure)

theorem bound_of_dense (a : Atlas A) (h : AnalyticSubset A E) (g : closure (E ∩ K) = E)
    (l : ∀ x ∈ E ∩ K, localDim A E x ≤ n) : Bounded A E n := by
  apply (bounded_iff a h).mpr
  intro F c x hx
  have m : x ∈ closure (F ∩ K) := (dense_on_component a h g c).symm ▸ hx
  obtain ⟨z,_,hz,k⟩ := mem_closure_iff.mp m univ isOpen_univ (mem_univ x)
  rw [pure a c.1.1 c.1.2.1 hx hz]
  exact (localDim_mono A (Eventually.of_forall fun _ u => c.1.2.2 u)).trans
    (l z ⟨c.1.2.2 hz,k⟩)
end Oka.Grauert.AnalyticDimension
