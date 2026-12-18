module

public import Oka.SplitExtensionThickening
public import Oka.FiniteExtensionCoherence
public import Oka.EvaluatedUnit

/-! The two summands of a split extension as modules over its base, with the explicit splitting maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SplitExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {A : Functions X}
variable (T : Thickening R A) (M : SheafOfModules.{0} R)
variable {U V P Q : Opens X} {x : X} {I : Type}

abbrev algebra := FiniteExtension.algebra (inclusion T M)

def baseIn : SheafOfModules.unit R ⟶ algebra T M :=
  { val := {
      app U := ModuleCat.ofHom (X := (SheafOfModules.unit R).val.obj U)
        (Y := (algebra T M).val.obj U)
        { toFun := incl T M U.unop
          map_add' := map_add _
          map_smul' := fun a b => map_mul (incl T M U.unop) a b }
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        exact Pair.ext (a := incl T M V.unop (ρ R i.unop.le s))
          (b := cut T M i.unop.le (incl T M U.unop s)) rfl (rst_zero M i.unop.le).symm } }

def nilIn : M ⟶ algebra T M where
  val := {
    app U := ModuleCat.ofHom (X := M.val.obj U) (Y := (algebra T M).val.obj U)
      { toFun := nil T M U.unop
        map_add' := map_add _
        map_smul' := fun a b => (scale T M a b).symm }
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact (cut_nil T M i.unop.le s).symm }

def baseOut : algebra T M ⟶ SheafOfModules.unit R where
  val := {
    app U := ModuleCat.ofHom (X := (algebra T M).val.obj U)
      (Y := (SheafOfModules.unit R).val.obj U)
      { toFun := proj T M U.unop
        map_add' := map_add _
        map_smul' := fun _ _ => rfl }
    naturality := by intro U V i; ext a; rfl }

def second (U : Opens X) : Pair T M U →+ Sec M U where
  toFun x := x.snd
  map_zero' := rfl
  map_add' _ _ := rfl

theorem mult (a : Coeff R U) (t : Pair T M U) :
    (incl T M U a * t).snd = a • t.snd := by
  change a • t.snd + t.fst • (0 : Sec M U) = _
  rw [smul_zero,add_zero]

def nilOut : algebra T M ⟶ M where
  val := {
    app U := ModuleCat.ofHom (X := (algebra T M).val.obj U) (Y := M.val.obj U)
      { toFun := second T M U.unop
        map_add' := map_add _
        map_smul' := fun a b => mult T M a b }
    naturality := by intro U V i; ext a; rfl }

theorem cross : baseIn T M ≫ nilOut T M = 0 := by ext U; rfl

theorem reverse_cross : nilIn T M ≫ baseOut T M = 0 := by ext U; rfl

abbrev row := ShortComplex.mk (baseIn T M) (nilOut T M) (cross T M)

def splitting : (row T M).Splitting := by
  refine ⟨baseOut T M,nilIn T M,?_,?_,?_⟩
  · ext U; rfl
  · ext U; rfl
  ext U s
  exact parts T M (U := U.unop) s
end Oka.Grauert.SplitExtension
