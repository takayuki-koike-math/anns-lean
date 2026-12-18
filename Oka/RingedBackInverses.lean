module

public import Oka.RingedBackModules

/-! The linear extension of the adjunction unit and its inverse on the stalks. -/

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
variable {A : Functions X} {B : Functions Y}
variable (T : Thickening R A) (D : Thickening S B)
open StalkRing
open scoped TensorProduct

variable (M)

def backMap : tensorModule σ c x T D M →ₗ[stalk R x] atModule d ((back σ).obj M) x :=
  extendStalk σ c d x (unit σ M) T D

def backInv : atModule d ((back σ).obj M) x →ₗ[stalk R x] tensorModule σ c x T D M :=
  realize σ c d x (fun z => tensorModule σ c z T D M) (fun z => tensorUnit σ c z T D M)

theorem backInv_unit (y : G c M (f x)) :
    backInv σ c d x M T D (stalkMap σ c d x (unit σ M) y) = tensorUnit σ c x T D M y :=
  realize_unit σ c d x (fun z => tensorModule σ c z T D M) (fun z => tensorUnit σ c z T D M) y

theorem backInv_left : Function.LeftInverse (backInv σ c d x M T D) (backMap σ c d x M T D) := by
  let _ := ring T x
  let _ := ring D (f x)
  let _ := structureAt c M (f x)
  let _ := structureAt d ((back σ).obj M) x
  exact ChangeScalars.retract (stalkMap σ c d x (unit σ M)) (backInv σ c d x M T D)
    (backInv_unit σ c d x M T D)

theorem backInv_right : Function.RightInverse (backInv σ c d x M T D) (backMap σ c d x M T D) := by
  intro z
  let L := (back σ).obj M
  let a (x : X) := (backMap σ c d x M T D).comp (backInv σ c d x M T D)
  let b (x : X) : atModule d L x →ₗ[stalk R x] atModule d L x := LinearMap.id
  refine unit_ext σ c d x (atModule d L) (M := M) a b ?_ z
  intro y t
  change backMap σ c d y M T D (backInv σ c d y M T D _) = _
  rw [backInv_unit]
  exact extend_unit σ c d y (unit σ M) T D t
end Oka.Grauert.Ringed
