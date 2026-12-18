module

public import Oka.AnalyticSpacePasteCofinal

/-! Universal base change is detected by all one-point analytic spaces with their full local rings, in any degree and without flatness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y}
variable {M : SheafOfModules.{0} X.R} (q : ℕ)
variable (h : ProperSupport f.base M) (m : Coherent X.R M)

def CommutesUniversally (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) : Prop :=
  ∀ (Z : AnalyticSpace) (k : Z ⟶ Y), IsIso (comparison f k q M)

include h m

theorem universal_mono_tests :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), Mono (comparison f k q M)) ↔
      ∀ (D : AnalyticSpace) (_ : Subsingleton D) (i : D ⟶ Y), Mono (comparison f i q M) :=
  ⟨fun l D _ i => l D i,fun l _ k =>
    cofinal_mono (FibreProduct.canonical f k) q h m fun z n =>
      ⟨n,le_rfl,l _ (thick_subsingleton z n) ((thickPoint z n).inclusion ≫ k)⟩⟩

theorem universal_epi_tests :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), Epi (comparison f k q M)) ↔
      ∀ (D : AnalyticSpace) (_ : Subsingleton D) (i : D ⟶ Y), Epi (comparison f i q M) :=
  ⟨fun l D _ i => l D i,fun l _ k =>
    cofinal_epi (FibreProduct.canonical f k) q h m fun z n =>
      ⟨n,le_rfl,l _ (thick_subsingleton z n) ((thickPoint z n).inclusion ≫ k)⟩⟩

theorem universal_iso_tests :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), IsIso (comparison f k q M)) ↔
      ∀ (D : AnalyticSpace) (_ : Subsingleton D) (i : D ⟶ Y), IsIso (comparison f i q M) :=
  ⟨fun l D _ i => l D i,fun l _ k =>
    cofinal_iso (FibreProduct.canonical f k) q h m fun z n =>
      ⟨n,le_rfl,l _ (thick_subsingleton z n) ((thickPoint z n).inclusion ≫ k)⟩⟩

variable {j : W ⟶ X} {g : W ⟶ Z} {k : Z ⟶ Y}

theorem change_of_universal (a : CommutesUniversally f M q) (sq : IsPullback j g f k) :
    IsIso (change sq q M) :=
  (canonical_tests sq q h m).2.2.mpr (a Z k)

theorem universal_stable (a : CommutesUniversally f M q) (sq : IsPullback j g f k) :
    CommutesUniversally g ((pull j).obj M) q := by
  intro T i
  let t := FibreProduct.canonical g i
  have := change_of_universal q h m a sq
  have b := (horizontal_iso sq t q M).mp (change_of_universal q h m a (t.paste_horiz sq))
  exact (isIso_comp_left_iff ((pull i).map (change sq q M)) (change t q _)).mp b
end BaseChange
end Oka.Grauert.AnalyticSpace
