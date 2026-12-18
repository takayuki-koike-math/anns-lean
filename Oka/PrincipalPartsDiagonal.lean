module

public import Oka.PrincipalPartsFamily
public import Oka.AnalyticSpaceBasePoints
public import Oka.AnalyticSpaceFibreExistence

/-! A marked fibre of the self fibre product. The point on the diagonal is canonical even for a singular or nonflat map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}

theorem point_comp (f : X ⟶ Y) (x : X) : pointIn x ≫ f = pointIn (f.base x) :=
  reduced_ext fun _ => rfl

theorem marked (t : IsPullback p q f f) (e : s ≫ p = 𝟙 X) (d : s ≫ q = 𝟙 X)
    (u : IsPullback a g f (pointIn (f.base x))) (h : a.base z = x) :
    ∃ i : U ⟶ W, IsPullback i g p (pointIn x) ∧ i ≫ q = a ∧ i.base z = s.base x := by
  have c : (g ≫ pointIn x) ≫ f = a ≫ f := by
    rw [Category.assoc,point_comp]
    exact u.w.symm
  let i := t.lift (g ≫ pointIn x) a c
  have l : i ≫ p = g ≫ pointIn x := t.lift_fst _ _ _
  have r : i ≫ q = a := t.lift_snd _ _ _
  refine ⟨i,IsPullback.of_right ?_ l t.flip,r,?_⟩
  · rw [r,point_comp]
    exact u
  apply (BaseChange.embedding t).injective
  exact Prod.ext ((base_apply l z).trans (base_apply e x).symm)
    ((base_apply r z).trans (h.trans (base_apply d x).symm))

theorem diagonal_length (t : IsPullback p q f f) (e : s ≫ p = 𝟙 X) (d : s ≫ q = 𝟙 X)
    (u : IsPullback a g f (pointIn (f.base x))) (h : a.base z = x)
    (m : Coherent X.R M) (n : ℕ) :
    Forster.number (family e ((pull q).obj M) n) x =
      LocalRank.lengthAt U.T U.scalars ((pull a).obj M) z (n+1) := by
  obtain ⟨i,w,b,l⟩ := marked t e d u h
  exact (family_length e w l (coherent_pull q m) n).trans (length_pull a b M z n)
end Oka.Grauert.AnalyticSpace.PrincipalParts
