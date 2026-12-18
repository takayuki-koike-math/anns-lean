module

public import Oka.PointFamilyValue

/-! Constructing maps into the family sheaf from linear data on the stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.PointFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V W : Opens X} (d : ℂ →+* Coeff R ⊤)
variable {M N : SheafOfModules.{0} R}
variable (E : ∀ x : X, ModuleCat.{0} (StalkRing.stalk R x))

abbrev linearAt (d : ℂ →+* Coeff R ⊤) (M : SheafOfModules.{0} R)
    (E : ∀ x : X, ModuleCat.{0} (StalkRing.stalk R x)) (x : X) : Type :=
  let _ := structureAt d M x
  G d M x →ₗ[StalkRing.stalk R x] E x

def assign (L : ∀ x, linearAt d M E x) : M ⟶ sheaf E where
  val := {
    app U := ModuleCat.ofHom (X := M.val.obj U) (Y := (sheaf E).val.obj U)
      { toFun s := (show family E U.unop from fun x => (L x.val) (germ d M x.property s))
        map_add' := by
          intro s t
          funext x
          exact (congrArg (L x.val) (at_add d x.property s t)).trans (map_add (L x.val) _ _)
        map_smul' := by
          intro r s
          funext x
          let _ := structureAt d M x.val
          exact (congrArg (L x.val) (act_germ d M x.property r s).symm).trans
            ((L x.val).map_smul (StalkRing.germ R x.property r) (germ d M x.property s)) }
    naturality := by
      intro U V i
      ext s
      funext x
      exact congrArg (L x.val) (at_res d i.unop.le x.property s) }

theorem assign_apply (L : ∀ x, linearAt d M E x) (x : X) (z : G d M x) :
    atStalk d E x (assign d E L) z = L x z := by
  obtain ⟨U,_,h,s,rfl⟩ := repr z (show x ∈ (⊤ : Opens X) from trivial)
  exact evaluate d E x _ h s

theorem atStalk_germ (a : M ⟶ sheaf E) (x : X) (h : x ∈ U) (s : Sec M U) :
    atStalk d E x a (germ d M h s) = sections E U (action a U s) ⟨x,h⟩ :=
  evaluate d E x a h s
end Oka.Grauert.PointFamily
