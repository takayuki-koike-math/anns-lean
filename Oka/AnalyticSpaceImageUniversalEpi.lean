module

public import Oka.AnalyticSpaceImageDetect
public import Oka.AnalyticSpaceFiniteLimits

/-! Every base change of a morphism is epic if this holds for maps from one-point test spaces. The maps from the test spaces need not be immersions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable {T : AnalyticSpace}

def UniversallyEpic (f : X ⟶ Y) : Prop :=
  ∀ (Z : AnalyticSpace) (k : Z ⟶ Y), Epi (pullback.snd f k)

def InfinitesimallyEpic (f : X ⟶ Y) : Prop :=
  ∀ (D : AnalyticSpace) (_ : Subsingleton D) (i : D ⟶ Y), Epi (pullback.snd f i)

include sq in
theorem factor_over (i : T ⟶ Z) :
    ∃ p : pullback f (i ≫ k) ⟶ W, p ≫ g = pullback.snd f (i ≫ k) ≫ i := by
  have e : pullback.fst f (i ≫ k) ≫ f = (pullback.snd f (i ≫ k) ≫ i) ≫ k := by
    rw [Category.assoc,pullback.condition]
  exact ⟨_,sq.lift_snd _ _ e⟩

include sq in
theorem epi_of_infinitesimal (a : InfinitesimallyEpic f) : Epi g := by
  constructor
  intro R b c e
  apply Infinitesimal.ext_by_jets
  intro D d i _
  have := a D d (i ≫ k)
  obtain ⟨p,t⟩ := factor_over sq i
  apply (cancel_epi (pullback.snd f (i ≫ k))).mp
  rw [← Category.assoc,← Category.assoc,← t,Category.assoc,Category.assoc,e]

theorem universal_iff (f : X ⟶ Y) :
    UniversallyEpic f ↔ InfinitesimallyEpic f :=
  ⟨fun a D _ i => a D i,fun a _ i => epi_of_infinitesimal (FibreProduct.canonical f i) a⟩

theorem UniversallyEpic.epi (a : UniversallyEpic f) : Epi f :=
  epi_of_infinitesimal (IsPullback.of_id_snd (f := f)).flip ((universal_iff _).mp a)

theorem UniversallyEpic.stable (a : UniversallyEpic f) (sq : IsPullback j g f k) :
    UniversallyEpic g := by
  intro D i
  exact epi_of_infinitesimal
    ((FibreProduct.canonical g i).paste_horiz sq) ((universal_iff _).mp a)
end BaseChange
end Oka.Grauert.AnalyticSpace
