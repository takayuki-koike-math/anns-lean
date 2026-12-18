module

public import Oka.RingedBackUniversal
public import Oka.ChangeScalarsRetract

/-! The two stalk modules and the linearization of a morphism into a direct image. -/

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

def atModule (d : ℂ →+* Coeff R ⊤) (N : SheafOfModules.{0} R) (x : X) :
    ModuleCat.{0} (stalk R x) :=
  let _ := structureAt d N x
  ModuleCat.of _ (G d N x)

def tensorModule (M : SheafOfModules.{0} S) : ModuleCat.{0} (stalk R x) :=
  let _ := ring T x
  let _ := ring D (f x)
  let _ := (scalar σ x).toAlgebra
  let _ := structureAt c M (f x)
  ModuleCat.of _ (stalk R x ⊗[stalk S (f x)] G c M (f x))

def extendStalk : tensorModule σ c x T D M →ₗ[stalk R x] atModule d N x := by
  let _ := ring T x
  let _ := ring D (f x)
  let _ := structureAt c M (f x)
  let _ := structureAt d N x
  exact ChangeScalars.extend (stalkMap σ c d x v)

def tensorUnit (M : SheafOfModules.{0} S) :
    testAt σ c (fun z => tensorModule σ c z T D M) M x := by
  let _ := ring T x
  let _ := ring D (f x)
  let _ := structureAt c M (f x)
  exact ChangeScalars.generator (scalar σ x) (G c M (f x))

theorem extend_unit (z : G c M (f x)) :
    extendStalk σ c d x v T D (tensorUnit σ c x T D M z) = stalkMap σ c d x v z := by
  let _ := ring T x
  let _ := ring D (f x)
  let _ := structureAt c M (f x)
  let _ := structureAt d N x
  exact ChangeScalars.on_unit (stalkMap σ c d x v) z
end Oka.Grauert.Ringed
