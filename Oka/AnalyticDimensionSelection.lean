module

public import Oka.AnalyticDimensionCut
public import Oka.ConvexInterpolation

/-! The union of a finite selection on each irreducible component is closed and discrete. -/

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

theorem selection (a : Atlas A) (h : AnalyticSubset A E) (S : Set X → Set X)
    (f : ∀ Z ∈ components A E, (S Z).Finite ∧ S Z ⊆ Z) :
    IsClosed (⋃ Z ∈ components A E, S Z) ∧ _root_.IsDiscrete (⋃ Z ∈ components A E, S Z) := by
  apply Convexity.closed_discrete
  intro p
  obtain ⟨L,k,hp⟩ := exists_compact_mem_nhds p
  obtain ⟨V,w,o,v⟩ := mem_nhds_iff.mp hp
  refine ⟨V,o,v,((on_compact a h k).biUnion (t := S) (fun Z u => (f Z u.1).1)).subset ?_⟩
  rintro y ⟨hy,z⟩
  obtain ⟨Z,kz,l⟩ := mem_iUnion₂.mp z
  exact mem_iUnion₂.mpr ⟨Z,⟨kz,y,(f Z kz).2 l,w hy⟩,l⟩

theorem zero_discrete (a : Atlas A) (h : AnalyticSubset A E) (b : Bounded A E 0) :
    _root_.IsDiscrete E := by
  have l := (selection a h id (fun Z k =>
    ⟨(zero_irreducible a k.1.1 k.1.2.1 (b.subset k.1.2.2)).finite,Subset.rfl⟩)).2
  change _root_.IsDiscrete (⋃ Z ∈ components A E, Z) at l
  rwa [← sUnion_eq_biUnion, cover a h] at l

theorem separating_discrete (a : Atlas A) (H : IsStein A) (h : IsClosed K)
    (k : _root_.IsDiscrete K) : ∃ s : A.Global, Set.InjOn (A.val s) K := by
  have l (n : ℕ) : (compactCovering X n ∩ K).Finite :=
    ((isCompact_compactCovering X n).inter_right h).finite (k.mono inter_subset_right)
  have t := countable_iUnion fun n => (l n).countable
  rw [← iUnion_inter,iUnion_compactCovering,univ_inter] at t
  have : Countable K := t.to_subtype
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat K
  obtain ⟨s,e⟩ := (Convexity.interpolation_iff a).mp H K h k (fun x => g x)
  refine ⟨s,?_⟩
  intro x hx y hy w
  exact congrArg Subtype.val (hg (show g ⟨x,hx⟩ = g ⟨y,hy⟩ from
    Nat.cast_injective (R := ℂ) ((e ⟨x,hx⟩).symm.trans (w.trans (e ⟨y,hy⟩)))))
end Oka.Grauert.AnalyticDimension
