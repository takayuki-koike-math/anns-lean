module

public import Oka.CurveTuples

/-! A matrix of local sections acts linearly on the ambient stalks and commutes with the parameter. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W Z : Opens Y} {p : Y} {I J L : Type}
variable {N M : SheafOfModules.{0} B.R}
variable (c : Coordinate B)
open ComplexStalk PowerBound Presentation
variable [Fintype I]
variable (s : I → Sec N U) (hp : p ∈ U)


abbrev Rows (c : Coordinate B) (I : Type) (p : Y) :=
  G c.atlas.scalars (tuples B.R I) p

def applyGerm (x : Rows c I p) : G c.atlas.scalars N p :=
  let e := repr x hp
  let h := e.choose_spec
  germ c.atlas.scalars N h.choose_spec.choose (combine s h.choose h.choose_spec.choose_spec.choose)

theorem applyGerm_spec (i : V ≤ U) (hv : p ∈ V) (x : Row B.R I V) :
    applyGerm c s hp (germ c.atlas.scalars (tuples B.R I) hv x) =
      germ c.atlas.scalars N hv (combine s i x) := by
  let e := repr (germ c.atlas.scalars (tuples B.R I) hv x) hp
  let h := e.choose_spec
  obtain ⟨W,hw,j,k,he⟩ := common h.choose_spec.choose_spec.choose_spec
  change cut j (show Row B.R I e.choose from h.choose_spec.choose_spec.choose) = cut k x at he
  unfold applyGerm
  dsimp only
  rw [← at_res c.atlas.scalars j hw,← at_res c.atlas.scalars k hw (combine s i x),
    ← combine_cut s h.choose j,← combine_cut s i k,he]

def matrix : Rows c I p →ₗ[ℂ] G c.atlas.scalars N p where
  toFun := applyGerm c s hp
  map_add' x y := by
    obtain ⟨V,i,hv,x,rfl⟩ := repr x hp
    obtain ⟨W,j,hw,y,rfl⟩ := repr y hv
    rw [← at_res c.atlas.scalars j hw,← at_add,applyGerm_spec c s hp (j.trans i),
      applyGerm_spec c s hp (j.trans i),applyGerm_spec c s hp (j.trans i)]
    exact (congrArg (germ c.atlas.scalars N hw)
      (lin_add s (j.trans i) (cut j x) y)).trans (at_add _ _ _ _)
  map_smul' a x := by
    obtain ⟨V,i,hv,x,rfl⟩ := repr x hp
    rw [RingHom.id_apply,← at_scale,applyGerm_spec c s hp i,applyGerm_spec c s hp i]
    exact (congrArg (germ c.atlas.scalars N hv)
      (lin_smul s i x _)).trans (at_scale _ _ _ _)

theorem matrix_germ (i : V ≤ U) (hv : p ∈ V) (x : Row B.R I V) :
    matrix c s hp (germ c.atlas.scalars (tuples B.R I) hv x) =
      germ c.atlas.scalars N hv (combine s i x) :=
  applyGerm_spec c s hp i hv x

theorem matrix_mult (x : Rows c I p) :
    matrix c s hp (mult c (tuples B.R I) p x) = mult c N p (matrix c s hp x) := by
  obtain ⟨V,i,hv,x,rfl⟩ := repr x hp
  rw [mult,mult,scale_germ,matrix_germ c s hp i,matrix_germ c s hp i,scale_germ]
  exact congrArg (germ c.atlas.scalars N hv) (lin_smul s i x _)

end Oka.Grauert.Curve
