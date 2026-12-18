module

public import Oka.AnalyticSpaceLerayChange

/-! Relative external tensor products and their higher direct images under universal base change for the first factor. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule BaseChange LeraySplitting


namespace Kunneth
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable {M : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} Z.R}
variable (h : ProperSupport f.base M) (m : Coherent X.R M) (n : Coherent Z.R N)

def exterior (j : W ⟶ X) (g : W ⟶ Z) (M : SheafOfModules.{0} X.R)
    (N : SheafOfModules.{0} Z.R) : SheafOfModules.{0} W.R :=
  Tensor.obj ((pull j).obj M) ((pull g).obj N)

theorem coherent (j : W ⟶ X) (g : W ⟶ Z) (m : Coherent X.R M) (n : Coherent Z.R N) :
    Coherent W.R (exterior j g M N) :=
  Tensor.coherent (coherent_pull j m) (coherent_pull g n)

def cross (M : SheafOfModules.{0} X.R) (N : SheafOfModules.{0} Z.R) (q : ℕ) :
    Tensor.obj ((pull k).obj ((image f q).obj M)) N ⟶ (image g q).obj (exterior j g M N) :=
  (Tensor.swap _ _).hom ≫ Tensor.map (𝟙 N) (change sq q M) ≫
    Projection.arrow g N ((pull j).obj M) q ≫
    (image g q).map (Tensor.swap ((pull g).obj N) ((pull j).obj M)).hom

include h m n

include sq in
theorem projection_iso (q : ℕ) (u : CommutesUniversally f M q) :
    IsIso (Projection.arrow g N ((pull j).obj M) q) :=
  (Projection.universal_iso q (proper_module sq h) (coherent_pull j m)).mp
    (universal_stable q h m u sq) n

theorem cross_iso (q : ℕ) (u : CommutesUniversally f M q) :
    IsIso (cross sq M N q) := by
  let _ := change_of_universal q h m u sq
  let _ := Tensor.map_iso (𝟙 N) (change sq q M)
  let _ := projection_iso sq h m n q u
  unfold cross
  infer_instance

def crossIso (q : ℕ) (u : CommutesUniversally f M q) :
    Tensor.obj ((pull k).obj ((image f q).obj M)) N ≅ (image g q).obj (exterior j g M N) :=
  let _ := cross_iso sq h m n q u
  asIso (cross sq M N q)

include sq in
theorem lifts (s : HasLifts f M) (u : ∀ q, CommutesUniversally f M (q+1)) :
    HasLifts g (exterior j g M N) := by
  have a := LeraySplitting.base sq s fun q => change_of_universal _ h m (u q) sq
  let r := Tensor.swap ((pull g).obj N) ((pull j).obj M)
  apply tensor_lifts g (Ringed.unit g.lift.σ N) r.hom a
  intro q
  have t := Projection.post (f := g) (Ringed.unit g.lift.σ N)
    (𝟙 (Tensor.obj ((pull g).obj N) ((pull j).obj M))) r.hom (q+1)
  rw [Category.id_comp] at t
  rw [← t]
  let _ := projection_iso sq h m n _ (u q)
  change IsIso (Projection.arrow g N ((pull j).obj M) (q+1) ≫ (image g (q+1)).map r.hom)
  infer_instance
end Kunneth
end Oka.Grauert.AnalyticSpace
