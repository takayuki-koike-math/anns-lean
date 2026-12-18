module

public import Oka.LocalDimensionRing
public import Oka.IdealTowerSingleton
public import Oka.IdealFamilyPull

/-! The local dimension of a fibre and of its intersection with a module support as the Krull dimension of an explicit quotient. -/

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

variable (u : Layers.Lift T H g) (a : Atlas A) (b : Atlas B)
include a b

theorem fibre_dim (x : X) :
    let _ := StalkRing.ring T x
    localDim A (Fiber f (f x)) x =
      ringKrullDim (stalk R x ⧸ (maximal H (f x)).map (pullAt u x)) := by
  let _ := StalkRing.ring T x
  have e := finite_analytic b (Set.finite_singleton (f x))
  have t := ideal_dim T a ((IdealFamily.analytic H b e).pulled u) x
  rw [zeros_pulled u _ a b,zeros_along H e.closed,IdealFamily.pulled,
    IdealFamily.along_point] at t
  exact t

theorem ideal_fibre (h : IdealFamily.Local P) (x : X) :
    let _ := StalkRing.ring T x
    localDim A (zeros P ∩ Fiber f (f x)) x =
      ringKrullDim (stalk R x ⧸ (P x ⊔ (maximal H (f x)).map (pullAt u x))) := by
  let _ := StalkRing.ring T x
  have e := finite_analytic b (Set.finite_singleton (f x))
  have t := ideal_dim T a (h.sup ((IdealFamily.analytic H b e).pulled u)) x
  rw [zeros_sup T a,zeros_pulled u _ a b,zeros_along H e.closed,Pi.sup_apply,
    IdealFamily.pulled,IdealFamily.along_point] at t
  exact t

theorem support_fibre (c : ℂ →+* Coeff R ⊤) (m : Coherent R M) (x : X) :
    let _ := StalkRing.ring T x
    localDim A (moduleSupport M ∩ Fiber f (f x)) x =
      ringKrullDim (stalk R x ⧸ (StalkAnnihilator.atPoint c M x ⊔
        (maximal H (f x)).map (pullAt u x))) := by
  let _ := StalkRing.ring T x
  rw [← StalkAnnihilator.support c m.1]
  exact ideal_fibre u a b (StalkAnnihilator.equations T c m) x
end Oka.Grauert.LocalDimension
