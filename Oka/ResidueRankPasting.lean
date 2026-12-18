module

public import Oka.ResidueRankCokernel

/-! Cokernel dimensions for pasted base change squares and independence of the chosen pullback. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.ResidueRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}

theorem corank_comp (v : P ⟶ Q) (w : Q ⟶ A) [IsIso w] (y : Y) :
    corank (v ≫ w) y = corank v y :=
  (corank_iso v (v ≫ w) (Iso.refl _) (asIso w) (Category.id_comp _).symm y).symm

theorem horizontal (s : IsPullback j g f k) (t : IsPullback a b g i) (q : ℕ)
    (M : SheafOfModules.{0} X.R) (p : D)
    [IsIso (change t q ((pull j).obj M))] :
    corank (change (t.paste_horiz s) q M) p = corank (change s q M) (i.base p) := by
  refine (corank_iso _ (changeOf (change s q M) t)
    (pullCompose k i ((image f q).obj M))
    ((image b q).mapIso (pullCompose j a M)) (horizontal_change s t q M) p).trans ?_
  unfold changeOf
  rw [corank_comp,corank_pull]

theorem horizontal_of_eq (s : IsPullback j g f k) (t : IsPullback a b g i) (q : ℕ)
    (M : SheafOfModules.{0} X.R) (p : D) [IsIso (change t q ((pull j).obj M))]
    {c : T ⟶ X} {l : D ⟶ Y} (u : IsPullback c b f l)
    (v : a ≫ j = c) (w : i ≫ k = l) :
    corank (change u q M) p = corank (change s q M) (i.base p) := by
  subst c l
  exact horizontal s t q M p

theorem same (s : IsPullback j g f k) (h : ProperSupport f.base M)
    (m : Coherent X.R M) {c : T ⟶ X} {p : T ⟶ Z} (t : IsPullback c p f k)
    (q : ℕ) (z : Z) :
    corank (change t q M) z = corank (change s q M) z := by
  let d := s.lift c p t.w
  have u : d ≫ j = c := s.lift_fst _ _ _
  have e : d ≫ g = p ≫ 𝟙 Z := (s.lift_snd _ _ _).trans (Category.comp_id _).symm
  have w : IsPullback d p g (𝟙 Z) :=
    IsPullback.of_right (by rw [u,Category.id_comp]; exact t) e s
  have := flat_change w (proper_module s h) (coherent_pull _ m)
    (open_flat (OpenImmersion.identity Z)) q
  exact horizontal_of_eq s w q M z t u (Category.id_comp k)

theorem canonical (s : IsPullback j g f k) (h : ProperSupport f.base M)
    (m : Coherent X.R M) (q : ℕ) (z : Z) :
    corank (change s q M) z = corank (comparison f k q M) z :=
  same (FibreProduct.canonical f k) h m s q z
end Oka.Grauert.AnalyticSpace.ResidueRank
