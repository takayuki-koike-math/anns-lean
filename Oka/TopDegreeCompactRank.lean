module

public import Oka.TopDegreeKernelRank

/-! Finite bounds for generators and relations when the module has compact support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open Forster Presentation

theorem compact_rank (H : IsStein Y.A) (m : Coherent Y.R N)
    {E : Set Y} (c : IsCompact E) : ∃ d : ℕ, ∀ y ∈ E, number N y ≤ d := by
  obtain ⟨I,i,s,U,u,g⟩ := Y.T.compact_theoremA H m c
  exact ⟨Fintype.card I,fun y h =>
    LocalRank.lower Y.T Y.scalars N y Y.atlas (Forster.constants Y) g (u h)⟩

theorem generator_bound (H : IsStein Y.A) (m : Coherent Y.R N)
    (c : IsCompact (moduleSupport N)) : ∃ d : ℕ, BoundedBy N d := by
  obtain ⟨d,h⟩ := compact_rank H m c
  refine ⟨d,fun y => ?_⟩
  by_cases e : y ∈ moduleSupport N
  · exact h _ e
  have u : y ∉ rankLocus N 1 := (positive_locus m).symm ▸ e
  change ¬ 1 ≤ number N y at u
  omega

theorem relation_bound (H : IsStein Y.A) (m : Coherent Y.R N)
    (c : IsCompact (moduleSupport N)) {d : ℕ} (a : Coherent Y.R A) (b : BoundedBy A d)
    (v : A ⟶ N) : ∃ e : ℕ, BoundedBy (kernel v) e := by
  obtain ⟨r,h⟩ := compact_rank H (kernel_coherent v a m) c
  refine ⟨max r d,fun y => ?_⟩
  by_cases e : y ∈ moduleSupport N
  · exact (h _ e).trans (le_max_left _ _)
  exact ((kernel_le v a e).trans (b _)).trans (le_max_right _ _)
end Oka.Grauert.AnalyticSpace.TopDegree
