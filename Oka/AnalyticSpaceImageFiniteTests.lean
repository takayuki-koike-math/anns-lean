module

public import Oka.AnalyticSpaceImageProperTests

/-! Proper image stability under all closed base changes is equivalent to tests on one-point thickenings. -/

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

/-- All infinitesimal subspaces supported at a single point, with the canonical pullback. -/
def TestsAt (f : X ⟶ Y) (h : IsProperMap f.base) (y : Y) : Prop :=
  ∀ (D : AnalyticSpace) (_ : Subsingleton D) (i : D ⟶ Y), ClosedImmersion i →
    ∀ d : D, i.base d = y → IsIso (comparison (FibreProduct.canonical f i) h)

theorem tests_iff (y : Y) : TestsAt f h y ↔ ExactAt f y := by
  constructor
  · intro t
    apply (exact_at_iff h y).mpr
    rintro I u ⟨n,v⟩
    obtain ⟨D,a,d,i,e,b,r⟩ := Infinitesimal.realize I u v
    have c := (closed_iff (FibreProduct.canonical f i) h b).mp (t D a i b d e) d
    subst y
    rw [← r,at_rfl]
    exact c
  intro p D a i b d e
  apply (closed_iff (FibreProduct.canonical f i) h b).mpr
  intro z
  have l : i.base z = y := (congrArg i.base (a.elim z d)).trans e
  rw [← l] at p
  exact p _

theorem all_closed (d : ∀ y, ExactAt f y) (a : ClosedImmersion k) :
    IsIso (comparison sq h) :=
  (closed_iff sq h a).mpr fun _ => d _ _

theorem all_closed_iff :
    (∀ (D : AnalyticSpace) (i : D ⟶ Y), ClosedImmersion i →
      IsIso (comparison (FibreProduct.canonical f i) h)) ↔ ∀ y, TestsAt f h y :=
  ⟨fun p _ D _ i b _ _ => p D i b,fun p _ i b =>
    all_closed (FibreProduct.canonical f i) h (fun y => (tests_iff h y).mp (p y)) b⟩

theorem obstruction {y : Y} (a : ¬ ExactAt f y) :
    ∃ (D : AnalyticSpace) (_ : Subsingleton D) (i : D ⟶ Y) (_ : ClosedImmersion i)
      (d : D), i.base d = y ∧ ¬ IsIso (comparison (FibreProduct.canonical f i) h) := by
  have t := (tests_iff h y).not.mpr a
  unfold TestsAt at t
  push Not at t
  obtain ⟨D,l,i,b,d,u⟩ := t
  exact ⟨D,l,i,b,d,u⟩
end ProperImage
end Oka.Grauert.AnalyticSpace
