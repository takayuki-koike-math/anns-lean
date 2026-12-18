module

public import Oka.AnalyticSpaceSteinSpecialize

/-! Universal Stein projections and their detection by infinitesimal spaces without a flatness or reducedness assumption. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan


namespace SteinProjection
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)

open BaseChange

def Universal (f : X ⟶ Y) : Prop :=
  ∀ (Z : AnalyticSpace) (k : Z ⟶ Y), SteinProjection (pullback.snd f k)

theorem Universal.base (u : Universal f) (sq : IsPullback j g f k) : SteinProjection g :=
  (pullback_iff sq).mpr (u _ _)

theorem Universal.projection (u : Universal f) : SteinProjection f :=
  u.base (IsPullback.of_id_snd (f := f)).flip

theorem Universal.stable (u : Universal f) (sq : IsPullback j g f k) : Universal g :=
  fun _ i => u.base ((FibreProduct.canonical g i).paste_horiz sq)

theorem Universal.epic (u : Universal f) : UniversallyEpic f :=
  fun Z k => (u Z k).epi

theorem of_thick (h : IsProperMap f.base)
    (a : ∀ y : Y, ∀ n, ∃ r ≥ n, SteinProjection ((thickPoint y r).map f)) :
    SteinProjection f := by
  apply (higherUnit_iff h).mp
  apply iso_of_thick (properSupport_of_proper h _) X.coherent (higherUnit f) Y.coherent.1
  intro y n
  obtain ⟨r,e,t⟩ := a y n
  exact ⟨r,e,(higherUnit_test ((thickPoint y r).isPullback f) h).mpr t⟩

theorem infinitesimal_iff (h : IsProperMap f.base) :
    Universal f ↔ ∀ (D : AnalyticSpace) (_ : Subsingleton D) (i : D ⟶ Y),
      SteinProjection (pullback.snd f i) := by
  refine ⟨fun a D _ i => a D i,fun a Z k => ?_⟩
  apply of_thick (pullback_proper f k h)
  intro z n
  let s := FibreProduct.canonical f k
  let t := (thickPoint z n).isPullback (pullback.snd f k)
  exact ⟨n,le_rfl,(pullback_iff (t.paste_horiz s)).mpr
    (a _ (thick_subsingleton z n) ((thickPoint z n).inclusion ≫ k))⟩

theorem universal_criterion :
    Universal f ↔ SteinProjection f ∧ CommutesUniversally f (functions X) 0 :=
  ⟨fun a => ⟨a.projection,fun Z k =>
    (change_iff (FibreProduct.canonical f k) a.projection).mpr (a Z k)⟩,
    fun ⟨t,l⟩ Z k => (change_iff (FibreProduct.canonical f k) t).mp (l Z k)⟩
end SteinProjection
end Oka.Grauert.AnalyticSpace
