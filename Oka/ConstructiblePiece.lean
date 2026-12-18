module

public import Oka.ConstructibleComponents

/-! Image of an analytic difference under a map proper on the larger closed set, by induction on the dimension of source components. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Constructible
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 210000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}

theorem empty_piece (f : X ⟶ Y) (e : E ⊆ F) (D : Set Y) :
    On Y (f.base '' (E \ F)) D := by
  rw [Set.sdiff_eq_empty.mpr e,Set.image_empty]
  exact On.empty Y D

theorem bounded_piece (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) (t : AnalyticSubset X.A F)
    (c : IsCompact D) (u : Bounded X.A E d) :
    On Y (f.base '' (E \ F)) D := by
  induction d generalizing E with
  | zero =>
    apply Constructible.by_components a h c
    intro T m
    obtain ⟨b,r,i⟩ := m.1
    by_cases e : T ⊆ F
    · exact empty_piece f e _
    obtain ⟨x,hx,hF⟩ := Set.not_subset.mp e
    have s := zero_irreducible X.atlas b r (u.subset i)
    have k : T \ F = T :=
      Set.Subset.antisymm sdiff_subset (fun y hy => ⟨hy,s hy hx ▸ hF⟩)
    rw [k]
    exact (of_analytic (remmert_on_subset f.hol X.atlas Y.atlas b (proper_subset h b.closed i))).on _
  | succ d ih =>
    apply Constructible.by_components a h c
    intro T m
    obtain ⟨b,r,i⟩ := m.1
    by_cases e : T ⊆ F
    · exact empty_piece f e _
    have p := proper_subset h b.closed i
    obtain ⟨A,g,j,w⟩ := open_part b r p t e
    have k := AnalyticSets.inter b (analytic_preimage f.hol g)
    have s : T ∩ f.base ⁻¹' A ⊂ T :=
      ⟨inter_subset_left,fun v => j.2 (image_subset_iff.mpr (v.trans inter_subset_right))⟩
    rw [Constructible.split w]
    exact ((Formula.piece (remmert_on_subset f.hol X.atlas Y.atlas b p) g).on D).union
      (ih k (proper_subset p k.closed s.1) (proper_bound X.atlas b r (u.subset i) k s))

theorem piece (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) (t : AnalyticSubset X.A F) :
    OnCompacts Y (f.base '' (E \ F)) := by
  intro D c
  apply Constructible.by_components a h c
  intro T m
  obtain ⟨b,r,i⟩ := m.1
  obtain ⟨_,u⟩ := PureDim.of_irreducible X.atlas b r
  exact bounded_piece b (proper_subset h b.closed i) t c u.bounded
end Oka.Grauert.AnalyticSpace.Constructible
