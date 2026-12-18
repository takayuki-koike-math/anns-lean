module

public import Oka.NormalizeWeakSheaf
public import Oka.NormalizeStein

/-! The structure map to the weak sheaf and its action on regular values. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

/-- Ring map from holomorphic functions to weak functions. -/
def inclusion (a : Atlas A) : A.R ⟶ weakSheaf a :=
  (projectionMap A).ringMap ≫ (sheafEquiv a).hom

abbrev weakScalar (a : Atlas A) (U : Opens X) :
    Coeff A.R U →+* weakSections A U :=
  ((inclusion a).hom.app (op U)).hom

theorem weakScalar_eq (a : Atlas A) (r : Coeff A.R U) :
    weakScalar a U r = sectionsEquiv a U (pull (projectionMap A).ringMap U r) := rfl

theorem weakScalar_value (a : Atlas A) (r : Coeff A.R U) (x : regularPart A U) :
    (weakScalar a U r).val x = A.ev ⟨x.val,x.property.1⟩ r := by
  have t := (projectionMap A).ev r ⟨lift a x.val,lift_mem a x.property.1⟩
  refine (descend_apply a (pull (projectionMap A).ringMap U r) x.property.1).trans
    (t.trans ?_)
  exact congrArg (fun y : U => A.ev y r) (Subtype.ext (base_lift a x.val))

/-- The intrinsic weak sheaf as a module over the structure sheaf. -/
abbrev weakModule (a : Atlas A) :=
  (SheafOfModules.restrictScalars (inclusion a)).obj (SheafOfModules.unit (weakSheaf a))

theorem weak_action (a : Atlas A) (r : Coeff A.R U) (s : Sec (weakModule a) U)
    (x : regularPart A U) :
    (show weakSections A U from r • s).val x =
      A.ev ⟨x.val,x.property.1⟩ r * (show weakSections A U from s).val x := by
  rw [← weakScalar_value a]
  rfl
end Oka.Grauert.Normalize
