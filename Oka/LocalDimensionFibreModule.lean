module

public import Oka.LocalDimensionModule

/-! The dimension at a point of the supported fibre is the support dimension of the corresponding quotient of the stalk module. -/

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

theorem quotient_supportDim {Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N]
    [Module.Finite Λ N] (I : Ideal Λ) :
    Module.supportDim Λ (N ⧸ (I • ⊤ : Submodule Λ N)) =
      ringKrullDim (Λ ⧸ (Module.annihilator Λ N ⊔ I)) := by
  rw [Module.supportDim,Module.support_quotient,Module.support_eq_zeroLocus,
    ringKrullDim_quotient,PrimeSpectrum.zeroLocus_sup]

theorem fibre_module_dim (u : Layers.Lift T H g) (a : Atlas A) (b : Atlas B)
    (c : ℂ →+* Coeff R ⊤) (m : Coherent R M) (x : X) :
    let _ := StalkRing.ring T x
    let _ := StalkModule.structureAt c M x
    localDim A (moduleSupport M ∩ Fiber f (f x)) x =
      Module.supportDim (stalk R x) (ComplexStalk.G c M x ⧸
        ((maximal H (f x)).map (pullAt u x) • ⊤ :
          Submodule (stalk R x) (ComplexStalk.G c M x))) := by
  let _ := StalkRing.ring T x
  let _ := StalkModule.structureAt c M x
  let _ : Module.Finite (stalk R x) (ComplexStalk.G c M x) := StalkModule.finite c M x m.1
  exact (support_fibre u a b c m x).trans
    (quotient_supportDim (N := ComplexStalk.G c M x)
      ((maximal H (f x)).map (pullAt u x))).symm
end Oka.Grauert.LocalDimension
