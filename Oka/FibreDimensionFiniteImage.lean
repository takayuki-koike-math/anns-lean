module

public import Oka.FibreDimensionExceptional

/-! The image of a proper map with finite fibres has the same dimension; equality on an irreducible set is detected by a single finite fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

theorem finite_over_iff (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) (y : Y) :
    (E ∩ Fiber f.base y).Finite ↔ y ∉ jumpOn f E 1 := by
  have c : IsCompact (E ∩ Fiber f.base y) :=
    compact_over h (isCompact_singleton (x := y))
  rw [← compact_zero (AnalyticSets.inter a (analytic_fibre f.hol Y.atlas y)) c]
  exact (not_jumpOn f a y 0).symm

theorem finite_image (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (b : ∀ y ∈ f.base '' E, (E ∩ Fiber f.base y).Finite) (n : ℕ) :
    Bounded Y.A (f.base '' E) n ↔ Bounded X.A E n := by
  refine ⟨fun u => ?_,image_bound a h⟩
  exact bounded_map X.atlas Y.atlas f.hol a (remmert_on_subset f.hol X.atlas Y.atlas a h)
    (mapsTo_image f.base E) u fun y hy =>
      (not_jumpOn f a y 0).mp ((finite_over_iff a h y).mp (b y hy))

theorem finite_some_iff (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) (u : PureDim X.A E n) :
    (∃ y ∈ f.base '' E, (E ∩ Fiber f.base y).Finite) ↔ PureDim Y.A (f.base '' E) n := by
  constructor
  · rintro ⟨y,hy,l⟩
    obtain ⟨k,q,t,v⟩ := dimensions a r h
    have e := u.unique t r.1
    have z : q = 0 := by
      by_contra ne
      apply (finite_over_iff a h y).mp l
      apply jump_mono f E (Nat.one_le_iff_ne_zero.mpr ne)
      rwa [jumpOn,all_lower a h t v.bounded]
    rwa [e,z,Nat.add_zero]
  intro v
  obtain ⟨y,hy,l⟩ := Set.not_subset.mp (excess (q := 0) a h u.bounded v r.1).2
  exact ⟨y,hy,(finite_over_iff a h y).mpr l⟩

theorem finite_dense (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (b : ∃ y ∈ f.base '' E, (E ∩ Fiber f.base y).Finite) :
    closure {y ∈ f.base '' E | (E ∩ Fiber f.base y).Finite} = f.base '' E := by
  obtain ⟨n,u⟩ := PureDim.of_irreducible X.atlas a r
  have t := (finite_some_iff a r h u).mp b
  simp only [finite_over_iff a h]
  exact dense_target (q := 0) a r h u.bounded t
end Oka.Grauert.AnalyticSpace.FibreDimension
