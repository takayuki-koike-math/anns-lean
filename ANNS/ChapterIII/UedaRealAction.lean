module

public import ANNS.ChapterIII.UedaEdgeClass

/-! # ANNS III.2.204. The real scalar action induced by the constant coefficient sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1820000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Cech

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {U : I → Opens X} {V : J → Opens X}

def scale (r : ℝ) : ℝ →+ ℝ where
  toFun x := r * x
  map_zero' := mul_zero r
  map_add' _ _ := mul_add _ _ _

theorem scale_add (X : TopCat.{0}) (r s : ℝ) :
    change X (scale (r+s)) = change X (scale r) + change X (scale s) := by
  ext U a
  apply Subtype.ext
  funext x
  exact add_mul r s (a.val x)

theorem scale_mul (X : TopCat.{0}) (r s : ℝ) :
    change X (scale (r*s)) = change X (scale s) ≫ change X (scale r) := by
  ext U a
  apply Subtype.ext
  funext x
  exact mul_assoc r s (a.val x)

theorem scale_one (X : TopCat.{0}) :
    change X (scale 1) = 𝟙 (GX X ℝ) := by
  ext U a
  apply Subtype.ext
  funext x
  exact one_mul (a.val x)

theorem scalar_add (r s : ℝ) (x : Class X ℝ) :
    onClass X (scale (r+s)) x = onClass X (scale r) x + onClass X (scale s) x := by
  unfold onClass
  rw [scale_add,Sheaf.H.map_add_apply]

/-- The scalars come from multiplication of locally constant real functions. -/
@[instance_reducible] def realModule (X : TopCat.{0}) : Module ℝ (Class X ℝ) where
  smul r x := onClass X (scale r) x
  smul_zero r := map_zero (onClass X (scale r))
  smul_add r x y := map_add (onClass X (scale r)) x y
  one_smul x := by
    change Sheaf.H.map (change X (scale 1)) 1 x = x
    rw [scale_one,Sheaf.H.map_id_apply]
  mul_smul r s x := by
    change Sheaf.H.map (change X (scale (r*s))) 1 x = _
    rw [scale_mul,Sheaf.H.map_comp_apply]
    rfl
  add_smul r s x := scalar_add r s x
  zero_smul x := by
    have e := scalar_add 0 0 x
    rw [zero_add] at e
    exact add_left_cancel ((add_zero _).trans e).symm

attribute [local instance] realModule

theorem real_smul (r : ℝ) (x : Class X ℝ) : r • x = onClass X (scale r) x := rfl

theorem class_smul (h : iSup U = ⊤) (a : Edges U ℝ) (ha : Closed a) (r : ℝ) :
    r • classOf h a ha =
      classOf h (cm U (change X (scale r)) 1 a) (by unfold Closed; rw [d_cm,ha,map_zero]) :=
  change_class h a ha (scale r)

end ANNS.ChapterIII.UedaEstimate.Cech

