module

public import Oka.ComponentsBoundary

/-! The open layer is dense in each component, and locally only one component occurs there. All incidences are constant in a common neighbourhood relative to the current closed set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable {T : Type} {Z L : Set Y}
variable {K F : Set Y} {P Q : Set Y} {I : Type}
variable (G : I → Set Y) (l : LocallyFinite G) (t : ∀ i, AnalyticSubset B (G i))
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (a : AnalyticSubset B E)

include b a l t

theorem dense_part (h : P ∈ components B E) :
    closure (P \ boundary G B E) = P :=
  h.1.2.1.dense b h.1.1 (boundary_analytic G l t b a) (proper_boundary G l t b a h)

theorem dense_layer : closure (E \ boundary G B E) = E := by
  refine Subset.antisymm (closure_minimal sdiff_subset a.closed) ?_
  intro p hp
  obtain ⟨Z,hz,k⟩ := mem_sUnion.mp ((cover b a).ge hp)
  have e := (dense_part G l t b a hz).ge k
  exact _root_.closure_mono (show Z \ boundary G B E ⊆ E \ boundary G B E from
    fun _ h => ⟨hz.1.2.2 h.1,h.2⟩) e

theorem stable (hp : p ∈ E \ boundary G B E) :
    ∃ P ∈ components B E, p ∈ P ∧
      ∀ᶠ y in 𝓝 p, y ∈ E → y ∈ P ∧ y ∉ boundary G B E ∧
        ∀ i, y ∈ G i ↔ P ⊆ G i := by
  obtain ⟨P,h,k⟩ := mem_sUnion.mp ((cover b a).ge hp.1)
  have d := avoid_boundary G h k hp.2
  refine ⟨P,h,k,?_⟩
  filter_upwards [(exceptional_analytic G l t b a P).closed.isOpen_compl.mem_nhds d,
    (boundary_analytic G l t b a).closed.isOpen_compl.mem_nhds hp.2] with y hy e hE
  have m : y ∈ P := by
    obtain ⟨Z,z,q⟩ := mem_sUnion.mp ((cover b a).ge hE)
    have u : Z = P := by_contra fun n => hy (Or.inr (mem_sUnion.mpr ⟨Z,⟨z,n⟩,q⟩))
    exact u ▸ q
  exact ⟨m,e,(outside G P m).mp fun t => hy (Or.inl t)⟩

theorem relative (hp : p ∈ E \ boundary G B E) :
    ∀ᶠ y in 𝓝 p, y ∈ E → ∀ i, y ∈ G i ↔ p ∈ G i := by
  obtain ⟨P,_,_,e⟩ := stable G l t b a hp
  filter_upwards [e] with y hy h i
  exact ((hy h).2.2 i).trans ((e.self_of_nhds hp.1).2.2 i).symm
end Oka.Grauert.Components
