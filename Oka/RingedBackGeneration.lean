module

public import Oka.RingedBackEquiv
public import Oka.ScalarRowsExact
public import Oka.StalkGenerationOpen

/-! Passing generators on an open set along a locally surjective linearized stalk map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule Stein.Thickening LocalRank
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)
variable {A : Functions X} {B : Functions Y}
variable (T : Thickening R A) (D : Thickening S B)
open StalkRing
open scoped TensorProduct
variable {I J : Type} [Fintype I] [Fintype J]
variable {s : I → Sec M U} {i : V ≤ U} {t : J → Row S I V}

def columnsOver (s : I → Sec M U) : I → Sec N (pre f U) :=
  fun j => upstairs σ N U (action v U (s j))

omit [Fintype I] in
theorem columns_germs (s : I → Sec M U) (hx : x ∈ pre f U) :
    germs d (columnsOver σ v s) hx =
      stalkMap σ c d x v ∘ germs c s (show f x ∈ U from hx) :=
  funext fun j => (on_germ σ c d x v (show f x ∈ U from hx) (s j)).symm

theorem combine_onto (h : Generates M s) (hx : f x ∈ U) :
    Function.Surjective (combine c s hx) := by
  let _ := structureAt c M (f x)
  have l := germs_generate c h hx
  dsimp only [generates] at l
  rw [← Fintype.range_linearCombination,LinearMap.range_eq_top] at l
  exact l

theorem generates_over (h : Generates M s)
    (l : ∀ x ∈ pre f U, Function.Surjective (IdealOver.tensor σ c d x v T D)) :
    Generates N (columnsOver σ v s) := by
  apply generates_of_germs d
  intro y hy
  let _ := ring T y
  let _ := ring D (f y)
  let _ := structureAt c M (f y)
  let _ := structureAt d N y
  dsimp only [generates]
  rw [← Fintype.range_linearCombination,LinearMap.range_eq_top,columns_germs σ c d y v]
  exact ScalarRows.onto (stalkMap σ c d y v) _ (combine_onto (f := f) c y h hy) (l y hy)
end Oka.Grauert.Ringed
