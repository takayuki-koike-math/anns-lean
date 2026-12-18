module

public import Oka.AnalyticDimensionDenseParts
public import Oka.AnalyticDimensionEquidimensional

/-! A component realizing the pointwise dimension, and strict dimension drop without global irreducibility. -/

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

theorem component_max (a : Atlas A) (h : AnalyticSubset A E) (hp : p ∈ E) :
    ∃ F ∈ components A E, p ∈ F ∧ localDim A F p = localDim A E p := by
  obtain ⟨n,e⟩ := localDim_finite a hp
  have b : ∀ F ∈ components A E, p ∈ F → Bounded A F n :=
    (through_iff a h p n).mp e.le
  rw [e]
  cases n with
  | zero =>
    rw [← cover a h] at hp
    obtain ⟨F,c,x⟩ := hp
    obtain ⟨d,k⟩ := localDim_finite a x
    refine ⟨F,c,x,le_antisymm (b F c x p x) ?_⟩
    rw [k,Nat.cast_le]
    exact Nat.zero_le _
  | succ n =>
    have l : ¬ localDim A E p ≤ n := by rw [e,Nat.cast_le]; omega
    rw [through_iff a h] at l
    push Not at l
    obtain ⟨F,c,x,k⟩ := l
    obtain ⟨d,u⟩ := PureDim.of_irreducible a c.1.1 c.1.2.1
    have t : n < d := lt_of_not_ge fun j => k (u.bounded.weaken j)
    exact ⟨F,c,x,le_antisymm (b F c x p x) ((Nat.cast_le.mpr t).trans (u p x).symm.le)⟩

theorem drop_dense (a : Atlas A) (h : AnalyticSubset A E) (t : AnalyticSubset A F)
    (i : F ⊆ E) (g : closure (E \ F) = E) (hp : p ∈ F) :
    localDim A F p + 1 ≤ localDim A E p := by
  obtain ⟨L,c,l,w⟩ := component_max a t hp
  obtain ⟨G,b,j⟩ := bigger a h (show L ∈ parts A E from
    ⟨c.1.1,c.1.2.1,c.1.2.2.trans i⟩)
  have ne : ¬ G ⊆ L := by
    intro v
    have eq : G ∩ Fᶜ = ∅ := eq_empty_of_forall_notMem fun _ u => u.2 (c.1.2.2 (v u.1))
    have r := dense_on_component a h (K := Fᶜ) g b
    rw [eq,closure_empty] at r
    exact b.1.2.1.1.ne_empty r.symm
  rw [← w]
  exact (drop a b.1.1 b.1.2.1 c.1.1 ⟨j,ne⟩ p).trans
    (localDim_mono A (Eventually.of_forall fun _ z => b.1.2.2 z))
end Oka.Grauert.AnalyticDimension
