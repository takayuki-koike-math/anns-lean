module

public import Oka.RingedAnalyticTheorem
public import Oka.LocalDimensionStalkBound

/-! Space, fibre, and coherent module dimensions stated directly on ringed complex spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {x : X} {y : Y} {E : Set X} {F : Set Y} {q n k : ℕ}

/-- Dimension of the original, possibly nonreduced local ring. -/
def spaceDim (x : X) : WithBot ℕ∞ :=
  let _ := StalkRing.ring a.analytic.thick x
  ringKrullDim (stalk R x)

def moduleDim (M : SheafOfModules.{0} R) (x : X) : WithBot ℕ∞ :=
  LocalDimension.stalkDim a.analytic.thick d M x

/-- Dimension of the quotient by the image of the maximal ideal of the target. -/
def relativeDim (x : X) : WithBot ℕ∞ :=
  let _ := StalkRing.ring a.analytic.thick x
  ringKrullDim (stalk R x ⧸ (maximal b.analytic.thick (f x)).map (scalar σ x))

def fibreModuleDim (M : SheafOfModules.{0} R) (x : X) : WithBot ℕ∞ :=
  LocalDimension.fibreDim (a.analytic.lift b.analytic m) d M x

theorem spaceDim_eq (x : X) : a.spaceDim x = localDim a.analytic.functions univ x :=
  (LocalDimension.ambient a.analytic.thick a.analytic.atlas x).symm

theorem moduleDim_eq (t : Coherent R M) (x : X) :
    a.moduleDim M x = localDim a.analytic.functions (moduleSupport M) x :=
  LocalDimension.stalkDim_eq a.analytic.thick d a.analytic.atlas t x

include m in
theorem relativeDim_eq (x : X) :
    a.relativeDim b (σ := σ) x = localDim a.analytic.functions (Fiber f (f x)) x :=
  (LocalDimension.fibre_dim (a.analytic.lift b.analytic m)
    a.analytic.atlas b.analytic.atlas x).symm

theorem fibreModuleDim_eq (t : Coherent R M) (x : X) :
    a.fibreModuleDim b m M x = localDim a.analytic.functions (moduleSupport M ∩ Fiber f (f x)) x :=
  LocalDimension.fibreDim_eq d (a.analytic.lift b.analytic m)
    a.analytic.atlas b.analytic.atlas t x
end Oka.Grauert.Ringed.IsComplexSpace
