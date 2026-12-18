module

public import Oka.ResidueRankPasting
public import Oka.AnalyticSpacePureReflect

/-! Cokernels of induced higher direct image maps under base change and the composition of pullbacks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 255000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange ResidueRank
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}

def after (j : W ⟶ X) (g : W ⟶ Z) (u : M ⟶ N) (q : ℕ) (z : Z) : ℕ :=
  corank ((image g q).map ((pull j).map u)) z

theorem of_change (s : IsPullback j g f k) (u : M ⟶ N) (q : ℕ) (z : Z)
    [IsIso (change s q M)] [IsIso (change s q N)] :
    after j g u q z = corank ((image f q).map u) (k.base z) :=
  (corank_iso _ _ (asIso (change s q M)) (asIso (change s q N))
    (BaseChange.natural s q u) z).symm.trans (corank_pull k _ z)

theorem pasted (a : T ⟶ W) (b : T ⟶ D) (j : W ⟶ X) (u : M ⟶ N) (q : ℕ) (p : D) :
    after (a ≫ j) b u q p = after a b ((pull j).map u) q p := by
  refine corank_iso _ _ ((image b q).mapIso (pullCompose j a M))
    ((image b q).mapIso (pullCompose j a N)) ?_ p
  change (image b q).map _ ≫ (image b q).map _ =
    (image b q).map _ ≫ (image b q).map _
  rw [← Functor.map_comp,← Functor.map_comp,pullCompose_natural]

theorem unchanged (s : IsPullback j g f k) (u : M ⟶ N)
    (h : ProperSupport f.base M) (m : Coherent X.R M)
    (l : ProperSupport f.base N) (n : Coherent X.R N)
    {c : T ⟶ X} {p : T ⟶ Z} (t : IsPullback c p f k) (q : ℕ) (z : Z) :
    after c p u q z = after j g u q z := by
  let d := s.lift c p t.w
  have v : d ≫ j = c := s.lift_fst _ _ _
  have e : d ≫ g = p ≫ 𝟙 Z := (s.lift_snd _ _ _).trans (Category.comp_id _).symm
  have w : IsPullback d p g (𝟙 Z) :=
    IsPullback.of_right (by rw [v,Category.id_comp]; exact t) e s
  have := flat_change w (proper_module s h) (coherent_pull _ m)
    (open_flat (OpenImmersion.identity Z)) q
  have := flat_change w (proper_module s l) (coherent_pull _ n)
    (open_flat (OpenImmersion.identity Z)) q
  rw [← v,pasted]
  exact of_change w _ q z
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
