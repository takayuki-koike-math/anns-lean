module

public import Oka.RingedBackAdjunction
public import Oka.PointFamilyAssign

/-! Semilinear maps into arbitrary point modules assemble to a sheaf morphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)
variable (E : ∀ x : X, ModuleCat.{0} (StalkRing.stalk R x))

abbrev testAt (M : SheafOfModules.{0} S) (x : X) : Type :=
  let _ := structureAt c M (f x)
  G c M (f x) →ₛₗ[scalar σ x] E x

variable (L : ∀ x, testAt σ c E M x)

def test : M ⟶ push σ (PointFamily.sheaf E) where
  val := {
    app U := ModuleCat.ofHom (X := M.val.obj U)
      (Y := (push σ (PointFamily.sheaf E)).val.obj U)
      { toFun s := (show PointFamily.family E (pre f U.unop) from
          fun y => L y.val (germ c M (show f y.val ∈ U.unop from y.property) s))
        map_add' := by
          intro s t
          funext y
          have h : f y.val ∈ U.unop := y.property
          exact (congrArg (L y.val) (at_add c h s t)).trans (map_add (L y.val) _ _)
        map_smul' := by
          intro r s
          funext y
          let _ := structureAt c M (f y.val)
          have h : f y.val ∈ U.unop := y.property
          have e := (L y.val).map_smulₛₗ (StalkRing.germ S h r) (germ c M h s)
          rw [scalar_germ] at e
          exact (congrArg (L y.val) (act_germ c M h r s).symm).trans e }
    naturality := by
      intro U V i
      ext s
      funext y
      exact congrArg (L y.val) (at_res c i.unop.le (show f y.val ∈ V.unop from y.property) s) }

theorem test_germ (h : f x ∈ U) (s : Sec M U) :
    PointFamily.sections E (pre f U)
      (upstairs σ _ U (action (test σ c E L) U s)) ⟨x,h⟩ =
        L x (germ c M h s) := rfl
end Oka.Grauert.Ringed
