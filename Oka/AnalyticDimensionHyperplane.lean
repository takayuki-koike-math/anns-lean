module

public import Oka.AnalyticDimensionSection

/-! A single Stein function gives the optimal pointwise dimension drop throughout an analytic subset. -/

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

open scoped ENat

theorem cut_at (a : Atlas A) (h : AnalyticSubset A E)
    (b : localDim A E p ≤ ((d+1 : ℕ) : WithBot ℕ∞))
    (g : AnalyticSubset A F) (i : F ⊆ E)
    (l : ∀ Z ∈ components A E, p ∈ Z → Z ⊆ F → Z.Subsingleton) :
    localDim A F p ≤ d := by
  apply (through_iff a g p d).mpr
  intro T t u
  obtain ⟨Z,z,v⟩ := bigger a h (parts_mono i t.1)
  by_cases k : Z ⊆ T
  · exact (singleton_bound a (l Z z (v u) (k.trans t.1.2.2))).subset v
  exact proper_bound a z.1.1 z.1.2.1 ((through_iff a h p (d+1)).mp b Z z (v u))
    t.1.1 ⟨v,k⟩

theorem simultaneous (a : Atlas A) (H : IsStein A) (h : AnalyticSubset A E) :
    ∃ s : A.Global, ∀ p : X, ∀ d : ℕ, localDim A E p ≤ ((d+1 : ℕ) : WithBot ℕ∞) →
      localDim A (E ∩ {x | A.val s x = A.val s p}) p ≤ d := by
  obtain ⟨s,r⟩ := separating_components a H h
  exact ⟨s,fun p d k => cut_at a h k (AnalyticSets.inter h (level a s _)) inter_subset_left
    (fun Z z _ v => r Z z _ fun _ u => (v u).2)⟩

theorem higher_iff (a : Atlas A) (H : IsStein A) (h : AnalyticSubset A E) (hp : p ∈ E) (d : ℕ) :
    ((d+1 : ℕ) : WithBot ℕ∞) < localDim A E p ↔
      ∀ s : A.Global, (d : WithBot ℕ∞) < localDim A (E ∩ {x | A.val s x = A.val s p}) p := by
  constructor
  · intro k s
    by_contra! l
    exact k.not_ge ((level_lower a h s hp).trans (by
      rw [Nat.cast_add,Nat.cast_one]
      exact add_le_add_left l _))
  intro t
  obtain ⟨s,k⟩ := simultaneous a H h
  exact lt_of_not_ge (fun b => (t s).not_ge (k p d b))
end Oka.Grauert.AnalyticDimension
