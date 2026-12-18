module

public import Oka.FibreCohomologySquares
public import Oka.FibreCohomologyMaps

/-! The comparison of the two direct images to the point over a base change, as a natural transformation. -/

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

abbrev pointFunctor (f : X ⟶ Y) (q : ℕ) (y : Y) :=
  pull (pullback.fst f (pointIn y)) ⋙ image (pullback.snd f (pointIn y)) q

def rebracket (j : W ⟶ X) (a : T ⟶ W) (p : T ⟶ Z) (q : ℕ) :
    pull (a ≫ j) ⋙ image p q ≅ pull j ⋙ pull a ⋙ image p q :=
  Functor.isoWhiskerRight (composeIso j a) (image p q) ≪≫
    Functor.associator (pull j) (pull a) (image p q)

def changePoint (s : IsPullback j g f k) (q : ℕ) (z : Z) :
    pointFunctor f q (k.base z) ⟶ pull j ⋙ pointFunctor g q z :=
  between (FibreProduct.canonical f (pointIn (k.base z)))
    ((FibreProduct.canonical g (pointIn z)).paste_horiz s) (point_unique _) q ≫
    (rebracket j (pullback.fst g (pointIn z)) (pullback.snd g (pointIn z)) q).hom

theorem changePoint_iso (s : IsPullback j g f k) (q : ℕ) (z : Z)
    (h : ProperSupport f.base M) (m : Coherent X.R M) :
    IsIso ((changePoint s q z).app M) := by
  have := between_iso (FibreProduct.canonical f (pointIn (k.base z)))
    ((FibreProduct.canonical g (pointIn z)).paste_horiz s) (point_unique _) q h m
  unfold changePoint
  rw [NatTrans.comp_app]
  infer_instance

theorem changePoint_natural (s : IsPullback j g f k) (q : ℕ) (z : Z) (u : M ⟶ N) :
    toPoint f u q (k.base z) ≫ (changePoint s q z).app N =
      (changePoint s q z).app M ≫ toPoint g ((pull j).map u) q z :=
  (changePoint s q z).naturality u
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
