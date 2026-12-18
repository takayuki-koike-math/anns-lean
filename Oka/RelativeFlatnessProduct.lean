module

public import Oka.RelativeFlatnessCartesian

/-! Regularity of a projection from a product with a space having regular parameters. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth RegularSequence AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y} {w : W}

open IsLocalRing

theorem point_maximal (p : pt) : maximalIdeal (pt.LocalRing p) = ⊥ := by
  rw [← map_maximalIdeal_of_surjective (pt.scalarAt p) (pt_scalar p),
    maximalIdeal_eq_bot,Ideal.map_bot]

theorem point_cut (k : X ⟶ pt) (x : X) : fibreCut k x = ⊥ := by
  rw [fibreCut,point_maximal,Ideal.map_bot]

def point_slice (k : X ⟶ pt) (x : X) : SliceRing k x ≃+* X.LocalRing x :=
  (Ideal.quotEquivOfEq (point_cut k x)).trans (RingEquiv.quotientBot _)

theorem to_point (k : X ⟶ pt) (x : X) (t : HasParameters (X.LocalRing x) n) :
    RegularAt k n x := by
  let _ := sliceLocal k x
  exact ⟨BaseChange.point_flat _ x,move_parameters (point_slice k x).symm t⟩

theorem product_regular (h : IsProduct j g) (t : HasParameters (X.LocalRing (j.base w)) n) :
    RegularAt g n w :=
  RegularAt.cartesian h (to_point _ _ t)

theorem second_regular (X Z : AnalyticSpace) (n : ℕ)
    (t : ∀ x : X, HasParameters (X.LocalRing x) n) :
    RegularFamily (ProductPatch.right X Z) :=
  family_of_all fun w => product_regular (ProductPatch.product X Z) (t (ProductPatch.left X Z |>.base w))
end Oka.Grauert.AnalyticSpace.RelativeFlatness
