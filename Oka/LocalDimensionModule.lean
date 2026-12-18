module

public import Oka.LocalDimensionStalkFibre
public import Mathlib.RingTheory.KrullDimension.Module
public import Oka.StalkModuleFinite

/-! The support dimension of the actual stalk module over the nonreduced local ring equals the analytic dimension of its support germ. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension StalkRing RegularSequence IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {q d n k : ℕ}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {T : Thickening R A} {H : Thickening S B} {g : Map A B f}
variable {P Q : IdealFamily.Ideals R} {c : ℂ →+* Coeff R ⊤}

theorem module_dim (T : Thickening R A) (a : Atlas A) (c : ℂ →+* Coeff R ⊤)
    (m : Coherent R M) (x : X) :
    let _ := StalkRing.ring T x
    let _ := StalkModule.structureAt c M x
    localDim A (moduleSupport M) x =
      Module.supportDim (stalk R x) (ComplexStalk.G c M x) := by
  let _ := StalkRing.ring T x
  let _ := StalkModule.structureAt c M x
  let _ : Module.Finite (stalk R x) (ComplexStalk.G c M x) := StalkModule.finite c M x m.1
  exact (support_dim T a c m x).trans
    (Module.supportDim_eq_ringKrullDim_quotient_annihilator (stalk R x) (ComplexStalk.G c M x)).symm
end Oka.Grauert.LocalDimension
