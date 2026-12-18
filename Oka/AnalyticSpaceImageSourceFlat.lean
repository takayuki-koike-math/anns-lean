module

public import Oka.AnalyticSpaceImageFiniteTests
public import Oka.AnalyticSpaceBaseFlatRange

/-! Proper images commute with arbitrary base change wherever a flat point lies over the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace ProperImage
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable (h : IsProperMap f.base)

open BaseChange

theorem zero_of_flat {x : X} (l : FlatAt f x) :
    equations f (f.base x) = ⊥ :=
  eq_bot_iff.mpr ((to_kernel f x).trans (RingHom.injective_iff_ker_eq_bot _ |>.mp l.injective).le)

include sq in
theorem at_of_source_flat (x : X) (l : FlatAt f x) (z : Z) (e : f.base x = k.base z) :
    equations g z = Ideal.map (k.stalkMap z) (equations f (k.base z)) := by
  obtain ⟨w,rfl,rfl⟩ := BaseChange.pair sq x z e
  have t : equations f (k.base (g.base w)) = ⊥ := e ▸ zero_of_flat l
  rw [zero_of_flat (stable sq w l),t,Ideal.map_bot]

include sq h in
theorem at_off_image (z : Z) (q : k.base z ∉ Set.range f.base) :
    equations g z = Ideal.map (k.stalkMap z) (equations f (k.base z)) := by
  have t : equations f (k.base z) = ⊤ :=
    Classical.byContradiction fun p => q ((locus f h).le p)
  have u : z ∉ (ideal g (BaseChange.proper sq h)).locus := by
    rw [inverse_locus sq h,ClosedIdeal.inverse_locus,locus]
    exact q
  rw [t,Ideal.map_top]
  exact not_not.mp u

theorem source_flat (t : ∀ y ∈ Set.range f.base, ∃ x, f.base x = y ∧ FlatAt f x) :
    IsIso (comparison sq h) := by
  rw [comparison_iso_iff,square_iff]
  apply ClosedIdeal.ext
  intro z
  by_cases q : k.base z ∈ Set.range f.base
  · obtain ⟨x,e,l⟩ := t _ q
    exact at_of_source_flat sq x l z e
  exact at_off_image sq h z q

theorem exact_of_flat {x : X} (l : FlatAt f x) (h : IsProperMap f.base) : ExactAt f (f.base x) := by
  apply (tests_iff h _).mp
  intro D u i _ d e
  rw [comparison_iso_iff,square_iff]
  apply ClosedIdeal.ext
  intro z
  exact at_of_source_flat (FibreProduct.canonical f i) x l z
    (e.symm.trans (congrArg i.base (u.elim d z)))
end ProperImage
end Oka.Grauert.AnalyticSpace
