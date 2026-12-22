module

public import Oka.CurveSelectAvoid

/-! A one-dimensional analytic germ through a boundary point, avoiding the exceptional set on a punctured neighborhood. -/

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

theorem cut_to_one (a : AnalyticSubset X.A E) (u : p ∈ E)
    (h : 0 < localDim X.A E p) (v : localDim X.A E p ≤ n) :
    ∃ C ⊆ E, AnalyticSubset X.A C ∧ p ∈ C ∧ localDim X.A C p = 1 := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero] at v
    exact (h.not_ge v).elim
  | succ n ih =>
    by_cases e : localDim X.A E p ≤ 1
    · obtain ⟨m,w⟩ := localDim_finite X.atlas u
      refine ⟨E,Subset.rfl,a,u,le_antisymm e ?_⟩
      rw [w] at h ⊢
      exact Nat.one_le_cast.mpr (Nat.cast_pos.mp h)
    obtain ⟨s,l⟩ := simultaneous X.atlas H a
    have r := (higher_iff X.atlas H a u 0).mp (by simpa using lt_of_not_ge e) s
    rw [Nat.cast_zero] at r
    obtain ⟨C,i,c,w,f⟩ := ih (AnalyticSets.inter a (level X.atlas s _)) ⟨u,rfl⟩ r (l p n v)
    exact ⟨C,i.trans inter_subset_left,c,w,f⟩

theorem slice (a : AnalyticSubset X.A E) (b : AnalyticSubset X.A F)
    (v : p ∈ closure (E \ F)) (l : p ∉ E \ F) :
    ∃ C : Set X, AnalyticSubset X.A C ∧ p ∈ C ∧ localDim X.A C p = 1 ∧
      ∀ᶠ x in 𝓝 p, x ∈ C → x ≠ p → x ∈ E \ F := by
  obtain ⟨D,i,g,z,w,q⟩ := positive_slice H a b v l
  obtain ⟨n,r⟩ := localDim_finite X.atlas z
  obtain ⟨C,u,c,t,f⟩ := cut_to_one H g z w r.le
  refine ⟨C,c,t,f,?_⟩
  filter_upwards [q] with x h m e using ⟨i (u m),fun j => e (h (u m) j)⟩
end Oka.Grauert.AnalyticSpace.CurveSelection
