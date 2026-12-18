module

public import Oka.IdealTowerSingleton
public import Oka.CurveClosedFibre
public import Oka.CurveLocalRank

/-! On an open coordinate curve the quotient by the closed-fibre ideal sheaf is the cokernel of multiplication by the parameter. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan StalkRing StalkModule RegularSequence IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (c : Coordinate B) (u : Layers.Lift T (unthick B) g)
variable (M : SheafOfModules.{0} R) (q : ℕ) (a : Atlas A)
variable (d : ℂ →+* Coeff R ⊤) (p : Y)

theorem parameter_ideal :
    Components.along (unthick B) {p} = (fun y => germIdeal y [c.parameter p]) := by
  funext y
  by_cases e : y = p
  · subst y
    let _ := StalkRing.ring (unthick B) p
    have h : germIdeal p ([] : List (Coeff B.R ⊤)) = ⊥ := by
      simp [germIdeal,Adic.ideal]
    rw [along_point,LocalRank.principal c,germIdeal_cons p (unthick B),h,sup_bot_eq]
  have he : Components.along (unthick B) {p} y = ⊤ := by
    by_contra w
    have t : y ∈ IdealFamily.zeros (Components.along (unthick B) {p}) := w
    rw [zeros_along _ isClosed_singleton] at t
    exact e t
  rw [he,eq_comm]
  by_contra w
  have l := (IdealFamily.zeros_iff (unthick B) c.atlas (fun z => germIdeal z [c.parameter p]) y).mp w
  exact e (c.only p y ((germIdeal_maximal y (unthick B) _).mp l _ List.mem_cons_self))

theorem parameter_presents :
    Presents d (IdealFamily.pulled u (Components.along (unthick B) {p}))
      (Parameter.proj u M (c.parameter p)) := by
  rw [parameter_ideal c p]
  have t := finite_pulled u d M [c.parameter p]
  change Presents d _ (Parameter.proj u M (c.parameter p) ≫ 𝟙 _) at t
  rwa [Category.comp_id] at t

variable (m : M.IsFiniteType)

def coefficientIso (m : M.IsFiniteType) :
    closedCoefficients u d {p} M ≅ Parameter.fibre u M (c.parameter p) :=
  let h := c.atlas.analytic_finite (Set.finite_singleton p)
  identify T d ((IdealFamily.analytic _ c.atlas h).pulled u) m
    (closed_presentation u d c.atlas h m) (parameter_presents c u M d p)

theorem coefficient_comm :
    toClosed u d {p} M ≫ (coefficientIso c u M d p m).hom =
      Parameter.proj u M (c.parameter p) :=
  identify_comm _ _ _ _ _ _
end Oka.Grauert.Curve
