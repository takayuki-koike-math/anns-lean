module

public import Oka.AnalyticSpacePasteIdentity
public import Oka.AnalyticSpaceBaseCanonical

/-! Compatibility with arbitrary choices of pullback objects, including the canonical mathlib pullback. -/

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
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable (s : IsPullback j g f k) (t : IsPullback a b g i)
variable {M : SheafOfModules.{0} X.R} (q : ℕ)
variable (h : ProperSupport f.base M) (m : Coherent X.R M)

theorem horizontal_tests {c : T ⟶ X} {l : D ⟶ Y} (r : IsPullback c b f l)
    (u : a ≫ j = c) (e : i ≫ k = l) (M : SheafOfModules.{0} X.R) :
    (Mono (change r q M) ↔ Mono (changeOf (change s q M) t)) ∧
    (Epi (change r q M) ↔ Epi (changeOf (change s q M) t)) ∧
    (IsIso (change r q M) ↔ IsIso (changeOf (change s q M) t)) := by
  subst c l
  exact ⟨horizontal_mono s t q M,horizontal_epi s t q M,horizontal_iso s t q M⟩

include h m

theorem same_tests {j' : T ⟶ X} {g' : T ⟶ Z} (r : IsPullback j' g' f k) :
    (Mono (change r q M) ↔ Mono (change s q M)) ∧
    (Epi (change r q M) ↔ Epi (change s q M)) ∧
    (IsIso (change r q M) ↔ IsIso (change s q M)) := by
  let d := s.lift j' g' r.w
  have u : d ≫ j = j' := s.lift_fst _ _ _
  have e : d ≫ g = g' ≫ 𝟙 Z := (s.lift_snd _ _ _).trans (Category.comp_id _).symm
  have w : IsPullback d g' g (𝟙 Z) :=
    IsPullback.of_right (by rw [u,Category.id_comp]; exact r) e s
  have x := horizontal_tests s w q r u (Category.id_comp k) M
  have y := identity_tests w (proper_module s h) (coherent_pull j m) (change s q M)
  exact ⟨x.1.trans y.1,x.2.1.trans y.2.1,x.2.2.trans y.2.2⟩

theorem canonical_tests :
    (Mono (change s q M) ↔ Mono (comparison f k q M)) ∧
    (Epi (change s q M) ↔ Epi (comparison f k q M)) ∧
    (IsIso (change s q M) ↔ IsIso (comparison f k q M)) :=
  same_tests (FibreProduct.canonical f k) q h m s
end BaseChange
end Oka.Grauert.AnalyticSpace
