module

public import ANNS.ChapterIII.BiholomorphicSheets

/-! # ANNS III.2.42. A holomorphic trivialization on every smaller open, without assuming the open is connected -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace Ramification

def HolomorphicSheets (A : Atlas X) (B : Atlas Y) (F : X → Y) (V : Opens Y) (I : Type) : Prop :=
  ∃ D : I → Opens X, (⋃ i, (D i : Set X)) = F ⁻¹' (V : Set Y) ∧
    Pairwise (fun i j ↦ Disjoint (D i : Set X) (D j : Set X)) ∧
    ∀ i, ∃ e : (A.openAtlas (D i)).Biholo (B.openAtlas V), ∀ p, (e.e p).val = F p

theorem UnramifiedOn.sheets {E : Set Y} (h : UnramifiedOn A B F E)
    (y : Y) (hy : y ∈ E) :
    ∃ U : Opens Y, y ∈ U ∧ (U : Set Y) ⊆ E ∧
      ∀ V : Opens Y, V ≤ U → HolomorphicSheets A B F V (F ⁻¹' {y}) := by
  obtain ⟨hd,D,hd',od,op,e,he⟩ := h.2.1 y hy
  let W : Opens Y := ⟨D,od⟩
  let a : ChartOver F W (F ⁻¹' {y}) := ⟨op,e,he⟩
  let U : Opens Y := ⟨D ∩ E,od.inter h.1⟩
  refine ⟨U,⟨hd',hy⟩,Set.inter_subset_right,fun V hv ↦ ?_⟩
  have v : V ≤ W := fun _ hp ↦ (hv hp).1
  have hl : ∀ p, F p ∈ V → LocalIso A B F p := fun p hp ↦ h.2.2 p (hv hp).2
  exact ⟨a.sheet v,a.sheet_union v,a.disjoint v,fun i ↦ ⟨a.sheetIso v i hl,fun _ ↦ rfl⟩⟩

end Ramification

end Atlas

end ANNS.ChapterIII.ComplexGeometry
