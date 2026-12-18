module

public import Oka.AnalyticSpaceImageFlat
public import Oka.AnalyticSpaceClosedTransition

/-! Comparison with the base change of a proper image as a nilpotent closed immersion. -/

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

def comparison :
    space g (BaseChange.proper sq h) ⟶ ((ideal f h).inverse k).space :=
  ClosedIdeal.transition (inverse_le sq h)

theorem comparison_fac :
    comparison sq h ≫ ((ideal f h).inverse k).inclusion = inclusion g (BaseChange.proper sq h) :=
  ClosedIdeal.transition_comp _

theorem comparison_over : comparison sq h ≫ (ideal f h).map k = map sq h := by
  apply (cancel_mono (inclusion f h)).mp
  rw [Category.assoc,map_over]
  change comparison sq h ≫ (ideal f h).map k ≫ (ideal f h).inclusion = _
  rw [← ClosedIdeal.square,← Category.assoc,comparison_fac]

theorem comparison_closed : ClosedImmersion (comparison sq h) :=
  ClosedIdeal.immersion_transition _

theorem comparison_homeo : IsHomeomorph (comparison sq h).base := by
  have t : Function.Surjective (comparison sq h).base :=
    ClosedIdeal.transition_onto _ (inverse_locus sq h)
  have c := (comparison_closed sq h).closed
  have o : Topology.IsOpenEmbedding (comparison sq h).base :=
    ⟨c.isEmbedding, by rw [Set.range_eq_univ.mpr t]; exact isOpen_univ⟩
  exact ⟨c.continuous,o.isOpenMap,c.injective,t⟩

theorem comparison_nil (z : space g (BaseChange.proper sq h)) :
    ∃ n : ℕ, ∀ᶠ w in 𝓝 z, (RingHom.ker ((comparison sq h).stalkMap w)) ^ n = ⊥ :=
  ClosedIdeal.transition_nil _ (inverse_locus sq h) z

theorem comparison_compact {K : Set Z} (u : IsCompact K) :
    ∃ (U : Opens Z) (n : ℕ), K ⊆ U ∧ ∀ w, (inclusion g (BaseChange.proper sq h)).base w ∈ U →
      (RingHom.ker ((comparison sq h).stalkMap w)) ^ n = ⊥ := by
  obtain ⟨V,n,p,b⟩ := ClosedIdeal.power_compact _ _ (inverse_locus sq h) u
  exact ⟨V,n,p,fun w hw => (ClosedIdeal.transition_power _ w n).mpr (b _ hw)⟩

theorem comparison_iso_iff : IsIso (comparison sq h) ↔
    IsPullback (inclusion g (BaseChange.proper sq h)) (map sq h) k (inclusion f h) :=
  (ClosedIdeal.transition_iso_iff _).trans (eq_comm.trans (square_iff sq h).symm)

theorem comparison_flat (l : ∀ z, BaseChange.FlatAt k z) : IsIso (comparison sq h) :=
  (comparison_iso_iff sq h).mpr (flat_square sq h l)
end ProperImage
end Oka.Grauert.AnalyticSpace
