module

public import Oka.PrincipalPartsFamilyChange

/-! Pulling the relative diagonal and its powers through a cartesian square. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {U V W X Y Z : AnalyticSpace}
variable {p q : W ⟶ X} {s : X ⟶ W} {a : U ⟶ W} {b : U ⟶ V} {j : V ⟶ X}
variable {t : V ⟶ U} {N : SheafOfModules.{0} W.R} {L : SheafOfModules.{0} U.R}
variable {M : SheafOfModules.{0} X.R}
variable {c : U ⟶ V} {f : X ⟶ Y} {g : V ⟶ Z} {i : Z ⟶ Y}
variable (u : IsPullback j g f i) (A : IsPullback p q f f) (B : IsPullback b c g g)

include u B in
theorem match_pair : (b ≫ j) ≫ f = (c ≫ j) ≫ f := by
  rw [Category.assoc,Category.assoc,u.w,← Category.assoc,← Category.assoc,B.w]

def cross : U ⟶ W :=
  A.lift (b ≫ j) (c ≫ j) (match_pair u B)

theorem cross_left : cross u A B ≫ p = b ≫ j := A.lift_fst _ _ _
theorem cross_right : cross u A B ≫ q = c ≫ j := A.lift_snd _ _ _

theorem cross_square : IsPullback (cross u A B) b p j := by
  apply IsPullback.of_right _ (cross_left u A B) A.flip
  rw [cross_right,u.w]
  exact B.flip.paste_horiz u

theorem cross_section (e : s ≫ p = 𝟙 X) (d : t ≫ b = 𝟙 V)
    (e' : s ≫ q = 𝟙 X) (d' : t ≫ c = 𝟙 V) :
    t ≫ cross u A B = j ≫ s := by
  apply A.hom_ext
  · rw [Category.assoc,Category.assoc,cross_left,e,Category.comp_id,← Category.assoc,d,Category.id_comp]
  · rw [Category.assoc,Category.assoc,cross_right,e',Category.comp_id,← Category.assoc,d',Category.id_comp]

def second_coeff (M : SheafOfModules.{0} X.R) :
    (pull (cross u A B)).obj ((pull q).obj M) ≅ (pull c).obj ((pull j).obj M) :=
  (pullCompose q (cross u A B) M).symm ≪≫
    eqToIso (congrArg (fun r => (pull r).obj M) (cross_right u A B)) ≪≫
    pullCompose j c M
end Oka.Grauert.AnalyticSpace.PrincipalParts
