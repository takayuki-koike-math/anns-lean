module

public import Oka.AnalyticSpaceProjectionCompatibility
public import Oka.AnalyticSpacePureFinite

/-! The projection morphism for a direct algebra and analytic base change form a canonical commutative square. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor BaseChange ProperImage


namespace Projection
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable (M : SheafOfModules.{0} X.R) (q : ℕ)

theorem multiply_adjunction (N : SheafOfModules.{0} Y.R) (P : SheafOfModules.{0} Z.R)
    (v : N ⟶ push k.lift.σ P) :
    multiply k v = multiply k (Ringed.unit k.lift.σ N) ≫ (direct k.lift.σ).map
      (Ringed.adjoint k.lift.σ v) := by
  have h := multiply_natural k (Ringed.unit k.lift.σ N) (𝟙 N) (Ringed.adjoint k.lift.σ v)
    v ((Category.id_comp v).trans (Ringed.triangle k.lift.σ v).symm)
  rw [Tensor.map_id,Category.id_comp] at h
  exact h

def transform :
    Tensor.obj ((pull f).obj (directStructure k)) M ⟶ push j.lift.σ ((pull j).obj M) :=
  Tensor.map (structureArrow sq.flip) (𝟙 M) ≫ multiply j (Ringed.unit j.lift.σ M)

def target :
    (image f q).obj (Tensor.obj ((pull f).obj (directStructure k)) M) ⟶
      push k.lift.σ ((image g q).obj ((pull j).obj M)) :=
  (image f q).map (transform sq M) ≫ exchange sq.w (𝟙 (push j.lift.σ ((pull j).obj M))) q

theorem square :
    arrow f (directStructure k) M q ≫ target sq M q =
      multiply k (Ringed.unit k.lift.σ ((image f q).obj M)) ≫
        (direct k.lift.σ).map (change sq q M) := by
  have h := compatible sq.w (Ringed.unit j.lift.σ M) q
  rw [factorization,Category.assoc,multiply_adjunction _ _ (exchange _ _ _)] at h
  exact h

variable (h : IsProperMap k.base) (e : FiniteOver k.base)
include h e

theorem transform_iso : IsIso (transform sq M) := by
  let _ := finite_structure_iso sq h e
  let _ := map_iso (structureArrow sq.flip) (𝟙 M)
  let _ := multiply_iso j M (finite_over sq.flip h e)
  unfold transform
  infer_instance

theorem target_iso : IsIso (target sq M q) := by
  let _ := transform_iso sq M h e
  let _ := exchange_iso sq.w (𝟙 (push j.lift.σ ((pull j).obj M))) (finite_over sq.flip h e) e q
  unfold target
  infer_instance
end Projection
end Oka.Grauert.AnalyticSpace
