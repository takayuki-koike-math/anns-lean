module

public import Oka.FibreCohomologyIdentity

/-! A natural comparison of the higher images for two choices of a cartesian square. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}
variable {d : T ⟶ W} {c : T ⟶ X} {p : T ⟶ Z} {l : Z ⟶ Y}

theorem lift_square (s : IsPullback j g f k) (t : IsPullback c p f l) (e : l = k) :
    IsPullback (s.lift c p (show c ≫ f = p ≫ k by rw [t.w,e])) p g (𝟙 Z) := by
  subst l
  let d := s.lift c p t.w
  have v : d ≫ j = c := s.lift_fst _ _ _
  have w : d ≫ g = p ≫ 𝟙 Z := (s.lift_snd _ _ _).trans (Category.comp_id _).symm
  exact IsPullback.of_right (by rw [v,Category.id_comp]; exact t) w s

def via_lift (j : W ⟶ X) (w : IsPullback d p g (𝟙 Z)) (u : d ≫ j = c) (q : ℕ) :
    pull j ⋙ image g q ⟶ pull c ⋙ image p q :=
  Functor.whiskerLeft (pull j) (idChange w q) ≫
    (Functor.associator (pull j) (pull d) (image p q)).inv ≫
    (Functor.isoWhiskerRight (align j d u) (image p q)).hom

theorem via_lift_iso (s : IsPullback j g f k) (w : IsPullback d p g (𝟙 Z))
    (u : d ≫ j = c) (q : ℕ) (h : ProperSupport f.base M) (m : Coherent X.R M) :
    IsIso ((via_lift j w u q).app M) := by
  have v := idChange_iso w q (proper_module s h) (coherent_pull j m)
  unfold via_lift
  rw [NatTrans.comp_app,NatTrans.comp_app,Functor.whiskerLeft_app]
  infer_instance

def between (s : IsPullback j g f k) (t : IsPullback c p f l) (e : l = k) (q : ℕ) :
    pull j ⋙ image g q ⟶ pull c ⋙ image p q :=
  via_lift j (lift_square s t e) (s.lift_fst _ _ _) q

theorem between_iso (s : IsPullback j g f k) (t : IsPullback c p f l) (e : l = k) (q : ℕ)
    (h : ProperSupport f.base M) (m : Coherent X.R M) : IsIso ((between s t e q).app M) :=
  via_lift_iso s (lift_square s t e) (s.lift_fst _ _ _) q h m
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
