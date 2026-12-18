module

public import Oka.PrincipalPartsFamily

/-! Arbitrary analytic base change of the coherent image of a section neighbourhood. -/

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

def direct_base (P : ClosedIdeal W) (u : IsPullback a b p j)
    (h : IsProperMap (P.inclusion ≫ p).base) (l : Function.Injective (P.inclusion ≫ p).base)
    (m : Coherent W.R N) :
    (pull j).obj (directCut p P N) ≅ directCut b (P.inverse a) ((pull a).obj N) :=
  let v := (P.isPullback a).flip.paste_vert u
  haveI : IsIso (change v 0 ((pull P.inclusion).obj N)) :=
    finite_change _ _ h (UnitMap.finite_of_injective _ h l) (coherent_pull _ m) _
  asIso (change v 0 ((pull P.inclusion).obj N)) ≪≫
    (image ((P.inverse a).inclusion ≫ b) 0).mapIso (pull_swap P a N)

theorem section_change (u : IsPullback a b p j) (e : s ≫ p = 𝟙 X) (d : t ≫ b = 𝟙 V)
    (l : t ≫ a = j ≫ s) :
    (sectionIdeal e).inverse a = sectionIdeal d := by
  have r : IsPullback t j a s := by
    apply IsPullback.of_right _ l u.flip
    rw [e,d]
    exact IsPullback.of_id_fst
  exact ((ClosedImmersion.of_retraction e).defining_pullback r).symm

def family_change (u : IsPullback a b p j) (e : s ≫ p = 𝟙 X) (d : t ≫ b = 𝟙 V)
    (l : t ≫ a = j ≫ s) (m : Coherent W.R N) (i : (pull a).obj N ≅ L) (n : ℕ) :
    (pull j).obj (family e N n) ≅ family d L n := by
  have h := (finite_section e).restrict n
  refine direct_base (FibreDimension.neighbourhood (sectionIdeal e) n) u h.1 h.2 m ≪≫ ?_
  rw [inverse_neighbourhood,section_change u e d l]
  exact (image _ 0).mapIso ((pull _).mapIso i)
end Oka.Grauert.AnalyticSpace.PrincipalParts
