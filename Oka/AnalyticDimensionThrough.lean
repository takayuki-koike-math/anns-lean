module

public import Oka.AnalyticDimensionLevels

/-! A bound at a single point is equivalent to the corresponding bound on the components through it. -/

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

theorem through (a : Atlas A) (h : AnalyticSubset A E) (p : X) :
    ∃ G ⊆ components A E, G.Finite ∧ (∀ Z ∈ G, p ∈ Z) ∧
      ∀ᶠ z in 𝓝 p, z ∈ E → z ∈ ⋃₀ G := by
  obtain ⟨L,i,k,e⟩ := (locally_finite a h).small p
  rw [cover a h] at e
  have : Finite L := k
  have l (Z : L) : ∀ᶠ z in 𝓝 p, z ∈ Z.val → p ∈ Z.val := by
    by_cases t : p ∈ Z.val
    · exact Eventually.of_forall fun _ _ => t
    filter_upwards [(i Z.property).1.1.closed.isOpen_compl.eventually_mem t] with y hy v
    exact (hy v).elim
  refine ⟨{Z ∈ L | p ∈ Z},fun _ w => i w.1,k.sep _,fun _ w => w.2,?_⟩
  filter_upwards [e,eventually_all.mpr l] with z hz b t
  obtain ⟨Z,u,v⟩ := hz.mpr t
  exact ⟨Z,⟨u,b ⟨Z,u⟩ v⟩,v⟩

theorem through_iff (a : Atlas A) (h : AnalyticSubset A E) (p : X) (d : ℕ) :
    localDim A E p ≤ d ↔ ∀ Z ∈ components A E, p ∈ Z → Bounded A Z d := by
  constructor
  · intro b Z z t x hx
    rw [pure a z.1.1 z.1.2.1 hx t]
    exact (localDim_mono A (Eventually.of_forall fun _ l => z.1.2.2 l)).trans b
  intro b
  obtain ⟨G,i,k,u,l⟩ := through a h p
  exact (localDim_mono A l).trans (finite_bound_union a k
    (fun Z z => ⟨(i z).1.1.closed,b Z (i z) (u Z z)⟩) p)

theorem isolated_iff (a : Atlas A) (h : AnalyticSubset A E) (p : X) :
    (∀ᶠ z in 𝓝 p, z ∈ E → z = p) ↔ localDim A E p ≤ 0 := by
  constructor
  · intro t
    exact (localDim_mono A (F := {p}) t).trans_eq (localDim_singleton a p)
  intro u
  have b := (through_iff a h p 0).mp (by rwa [Nat.cast_zero])
  obtain ⟨G,i,k,v,l⟩ := through a h p
  filter_upwards [l] with z hz t
  obtain ⟨Z,f,g⟩ := hz t
  have r := i f
  exact zero_irreducible a r.1.1 r.1.2.1 (b Z r (v Z f)) g (v Z f)
end Oka.Grauert.AnalyticDimension
