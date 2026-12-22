module

public import Oka.AnalyticDimensionDrop
public import Oka.AnalyticDimensionHyperplane
public import Oka.ConstructibleClosure

/-! An irreducible component through a boundary point of an analytic difference, with room for a one-dimensional slice. -/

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

theorem component (a : AnalyticSubset X.A E) (b : AnalyticSubset X.A F)
    (h : p ∈ closure (E \ F)) (w : p ∉ E \ F) :
    ∃ C ⊆ E, AnalyticSubset X.A C ∧ p ∈ C ∧ p ∈ F ∧
      localDim X.A (C ∩ F) p + 1 ≤ localDim X.A C p := by
  have l : p ∈ E := closure_minimal sdiff_subset a.closed h
  have v : p ∈ F := by_contra fun m => w ⟨l,m⟩
  obtain ⟨G,g,_,t,s⟩ := through X.atlas a p
  obtain ⟨x,⟨u,r⟩,k⟩ := ((mem_closure_iff_frequently.mp h).and_eventually s).exists
  obtain ⟨C,c,e⟩ := mem_sUnion.mp (k u)
  have i : C ∩ F ⊂ C := ⟨inter_subset_left,fun j => r (j e).2⟩
  have j := g c
  exact ⟨C,j.1.2.2,j.1.1,t C c,v,AnalyticDimension.drop X.atlas j.1.1 j.1.2.1
    (AnalyticSets.inter j.1.1 b) i p⟩
end Oka.Grauert.AnalyticSpace.CurveSelection
