module

public import Oka.FibreDimensionJumpBound
public import Oka.AnalyticDimensionEquidimensional
public import Oka.ComponentsMap

/-! For a proper restriction on an irreducible set the image dimension determines the expected fibre dimension. -/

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

theorem jump_subset (f : X ⟶ Y) (E : Set X) (q : ℕ) :
    jumpOn f E q ⊆ f.base '' E :=
  Set.image_mono fun _ h => h.1

theorem jump_excess_empty (f : X ⟶ Y) (u : Bounded X.A E n) (l : n < q) :
    jumpOn f E q = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro y ⟨x,hx,_⟩
  have v := u.subset (show E ∩ fibreSet f x ⊆ E from inter_subset_left) x ⟨hx.1,rfl⟩
  exact l.not_ge (Nat.cast_le.mp (hx.2.trans v))

theorem dimensions (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) :
    ∃ n q : ℕ, PureDim X.A E (n+q) ∧ PureDim Y.A (f.base '' E) n := by
  obtain ⟨m,u⟩ := PureDim.of_irreducible X.atlas a r
  obtain ⟨d,v⟩ := PureDim.of_irreducible Y.atlas
    (remmert_on_subset f.hol X.atlas Y.atlas a h) (Components.image_irreducible f.hol r)
  have l := v.le (r.1.image f.base) (image_bound a h u.bounded)
  exact ⟨d,m-d,by simpa only [Nat.add_sub_of_le l] using u,v⟩

theorem excess (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (u : Bounded X.A E (n+q)) (v : PureDim Y.A (f.base '' E) n) (e : E.Nonempty) :
    jumpOn f E (q+1) ⊂ f.base '' E := by
  refine ⟨jump_subset f E _,fun i => ?_⟩
  cases n with
  | zero =>
    rw [zero_add] at u
    rw [jump_excess_empty f u (Nat.lt_succ_self q)] at i
    exact (e.image f.base).not_subset_empty i
  | succ d =>
    rw [show d+1+q = d+(q+1) by omega] at u
    exact (Nat.lt_succ_self d).not_ge (v.le (e.image f.base) ((jumpOn_bound a h u).subset i))

theorem all_lower (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (u : PureDim X.A E (n+q)) (v : Bounded Y.A (f.base '' E) n) :
    onSet f E q = E := by
  refine Subset.antisymm (fun _ hx => hx.1) (fun x hx => ⟨hx,?_⟩)
  exact u.fibre_lower X.atlas Y.atlas f.hol a
    (remmert_on_subset f.hol X.atlas Y.atlas a h) (mapsTo_image f.base E) v hx
end Oka.Grauert.AnalyticSpace.FibreDimension
