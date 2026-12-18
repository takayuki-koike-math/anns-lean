module

public import Oka.CurveParameterFlat
public import Oka.CechColumns

/-! Flatness of the actual morphism of local rings over a coordinate curve follows from injectivity of multiplication by its parameter. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan StalkRing StalkModule RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (c : Coordinate B) (u : Layers.Lift T (unthick B) g)
variable (M : SheafOfModules.{0} R) (q : ℕ) (a : Atlas A)
variable (d : ℂ →+* Coeff R ⊤) (p : Y)

theorem germ_injective (T : Thickening R A) (z : Coeff R ⊤)
    (h : Mono (Parameter.times T (SheafOfModules.unit R) z)) (x : X) :
    Function.Injective (fun a : stalk R x => global R x z * a) := by
  intro a b
  obtain ⟨U,hx,s,t,rfl,rfl⟩ := StalkRing.pair a b
  simp only
  rw [global,← StalkRing.restrict R le_top hx z,← map_mul,← map_mul]
  intro e
  obtain ⟨V,hv,i,j,k⟩ := StalkRing.common e
  rw [map_mul,map_mul,Transfer.rr] at k
  have w : ρ R i s = ρ R j t := Cech.inj h V k
  rw [← StalkRing.restrict R i hv,← StalkRing.restrict R j hv,w]

theorem flat_local (x : X) (h : Parameter.Regular u (SheafOfModules.unit R)
    (c.parameter (f x))) :
    let _ := StalkRing.ring (unthick B) (f x)
    let _ := StalkRing.ring T x
    let _ := (pullAt u x).toAlgebra
    Module.Flat (stalk B.R (f x)) (stalk R x) := by
  let y := f x
  let _ := StalkRing.ring (unthick B) y
  let _ := StalkRing.isLocal (unthick B) c.atlas y
  let _ := StalkRing.reduced_noetherian c.atlas y
  let _ := StalkRing.ring T x
  let _ := (pullAt u x).toAlgebra
  have e : Ideal.span {StalkRing.global B.R y (c.parameter y)} =
      IsLocalRing.maximalIdeal (stalk B.R y) :=
    (LocalRank.principal c y).symm.trans (StalkRing.maximal_eq (unthick B) c.atlas y)
  apply SmoothCurve.flat_of_injective e
  change Function.Injective (fun s : stalk R x =>
    pullAt u x (StalkRing.global B.R (f x) (c.parameter y)) * s)
  rw [pullAt_global]
  exact germ_injective T _ h x
end Oka.Grauert.Curve
