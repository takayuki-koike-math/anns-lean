module

public import Oka.AnalyticSpaceSteinBase
public import Oka.AnalyticSpaceSteinUniversal
public import Oka.AnalyticSpaceSteinFibre
public import Oka.AnalyticSpaceBaseFlatStable

/-! Changing the base of the two arrows of a Stein factorization. The topology is stable under arbitrary changes and the full factorization under flat ones. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace SteinChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable {P P' : AnalyticSpace} {q : X ⟶ P} {d : P ⟶ Y}
variable {r : P' ⟶ P} {b : P' ⟶ Z}
variable (h : IsSteinFactorization f q d) (t : IsPullback r b d k)

def first : W ⟶ P' :=
  t.lift (j ≫ q) g (by rw [Category.assoc,h.factor,sq.w])

theorem factor : first sq h t ≫ b = g := t.lift_snd _ _ _

theorem square : IsPullback j (first sq h t) q r :=
  IsPullback.of_bot (by rw [factor,h.factor]; exact sq) (t.lift_fst _ _ _).symm t

theorem proper : IsProperMap (first sq h t).base :=
  BaseChange.proper (square sq h t) h.projection.proper

theorem connected (z : P') : IsConnected (Fiber (first sq h t).base z) :=
  BaseChange.connected_fibre (square sq h t) _ (h.projection.connected _)

theorem onto : Function.Surjective (first sq h t).base :=
  fun z => (connected sq h t z).nonempty

include h t in
theorem finite : FiniteOver b.base := BaseChange.finite_over t h.proper h.finite

theorem iff_projection :
    IsSteinFactorization g (first sq h t) b ↔ SteinProjection (first sq h t) :=
  ⟨fun e => e.projection,fun e =>
    ⟨factor sq h t,e,BaseChange.proper t h.proper,finite h t⟩⟩

theorem flat (c : ∀ z, BaseChange.FlatAt k z) :
    IsSteinFactorization g (first sq h t) b :=
  (iff_projection sq h t).mpr (SteinProjection.flat (square sq h t) h.projection
    (fun z => BaseChange.stable_left t z (c _)))

theorem of_comparison (c : IsIso (BaseChange.change (square sq h t) 0
    (SheafOfModules.unit X.R))) :
    IsSteinFactorization g (first sq h t) b :=
  (iff_projection sq h t).mpr
    (SteinProjection.of_comparison (square sq h t) h.projection c)
end SteinChange
end Oka.Grauert.AnalyticSpace
