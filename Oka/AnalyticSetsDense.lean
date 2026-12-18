module

public import Oka.AnalyticSetsDecomposition

/-! Each component has a dense relatively open part disjoint from all other components. Subfamilies remain analytic. -/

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

variable (a : AnalyticSubset B E) (h : Z ∈ components B E)
include b a

theorem subfamily (i : G ⊆ components B E) : AnalyticSubset B (⋃₀ G) :=
  ((locally_finite b a).mono i).analytic fun _ t => (i t).1.1

include h
theorem omitted (i : G ⊆ components B E) (n : Z ∉ G) : ¬ Z ⊆ ⋃₀ G := by
  intro k
  obtain ⟨L,t,e⟩ := h.1.2.1.member b h.1.1 ((locally_finite b a).mono i)
    (fun _ u => (i u).1.1) k
  exact n (((incomparable B E).eq h (i t) e).symm ▸ t)

theorem dense : closure (Z \ ⋃₀ (components B E \ {Z})) = Z :=
  h.1.2.1.dense b h.1.1 (subfamily b a sdiff_subset)
    (omitted b a h sdiff_subset fun k => k.2 rfl)

theorem uncovered : ∃ p ∈ Z, ∀ F ∈ components B E, p ∈ F → F = Z := by
  have n := omitted b a h (G := components B E \ {Z}) sdiff_subset (fun k => k.2 rfl)
  obtain ⟨p,hp,u⟩ := Set.not_subset.mp n
  exact ⟨p,hp,fun F t k => by_contra fun e => u (mem_sUnion.mpr ⟨F,⟨t,e⟩,k⟩)⟩
end Oka.Grauert.AnalyticSets
