module

public import Oka.AnalyticSpacePasteIndependent

/-! Cofinal infinitesimal tests for any base change of a coherent sheaf with proper support, with no flatness assumption. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable {M : SheafOfModules.{0} X.R} (q : ℕ)
variable (h : ProperSupport f.base M) (m : Coherent X.R M)

include h m

theorem cofinal_mono
    (b : ∀ z : Z, ∀ n, ∃ r ≥ n, Mono (comparison f ((thickPoint z r).inclusion ≫ k) q M)) :
    Mono (change sq q M) := by
  apply mono_of_thick (change sq q M) (coherent_pull k (on_support f h m q)).1
  intro z n
  obtain ⟨r,e,t⟩ := b z n
  let u := (thickPoint z r).isPullback g
  exact ⟨r,e,(horizontal_mono sq u q M).mp
    ((canonical_tests (u.paste_horiz sq) q h m).1.mpr t)⟩

theorem cofinal_epi
    (b : ∀ z : Z, ∀ n, ∃ r ≥ n, Epi (comparison f ((thickPoint z r).inclusion ≫ k) q M)) :
    Epi (change sq q M) := by
  apply epi_of_thick (proper_module sq h) (coherent_pull j m) (change sq q M)
  intro z n
  obtain ⟨r,e,t⟩ := b z n
  let u := (thickPoint z r).isPullback g
  exact ⟨r,e,(horizontal_epi sq u q M).mp
    ((canonical_tests (u.paste_horiz sq) q h m).2.1.mpr t)⟩

theorem cofinal_iso
    (b : ∀ z : Z, ∀ n, ∃ r ≥ n, IsIso (comparison f ((thickPoint z r).inclusion ≫ k) q M)) :
    IsIso (change sq q M) := by
  apply iso_of_thick (proper_module sq h) (coherent_pull j m) (change sq q M)
    (coherent_pull k (on_support f h m q)).1
  intro z n
  obtain ⟨r,e,t⟩ := b z n
  let u := (thickPoint z r).isPullback g
  exact ⟨r,e,(horizontal_iso sq u q M).mp
    ((canonical_tests (u.paste_horiz sq) q h m).2.2.mpr t)⟩
end BaseChange
end Oka.Grauert.AnalyticSpace
