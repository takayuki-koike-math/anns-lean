module

public import Oka.CurveParameterFlat
public import Oka.CurveStructureFlat
public import Oka.CurveDomains
public import Oka.ParameterSupport

/-! Relative flatness along one fibre over a curve is equivalent to injectivity of multiplication by the corresponding parameter on the sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf StalkRing StalkModule RegularSequence ComplexStalk
open scoped Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 116000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (c : Coordinate B) (u : Layers.Lift T (unthick B) g)
variable (M : SheafOfModules.{0} R) (q : ℕ) (a : Atlas A)
variable (d : ℂ →+* Coeff R ⊤) (p : Y)

include a in
theorem nonzero_scale (T : Thickening R A) (w : Coeff R ⊤) (x : X)
    (e : Parameter.value T w x ≠ 0) : Function.Injective (scale T d M x w) := by
  let _ := StalkRing.ring T x
  let _ := structureAt d M x
  have b : IsUnit (StalkRing.global R x w) := by
    rw [StalkRing.unit_iff T a,eval_global]
    exact e
  intro s t h
  apply b.smul_left_cancel.mp
  exact (global_act d M x T w s).trans (h.trans (global_act d M x T w t).symm)

theorem parameter_regular : BaseRegular (unthick B) p [c.parameter p] := by
  let _ := StalkRing.ring (unthick B) p
  apply (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mpr
  apply germ_injective (unthick B) (c.parameter p) _ p
  apply (monic c.atlas.scalars _).mpr
  intro x
  by_cases e : x = p
  · subst x
    exact unit_injective c p
  exact nonzero_scale (SheafOfModules.unit B.R) c.atlas c.atlas.scalars
    (unthick B) _ _ (fun h => e (c.only p x h))

include a in
theorem regular_of_flat_along (h : FlatAlong u M p d) :
    Parameter.Regular u M (c.parameter p) := by
  apply (monic d _).mpr
  intro x
  by_cases v : f x = p
  · exact ((along_cons u M p d).mp
      (along_flat u M p d h (parameter_regular c p))).1 x v
  apply nonzero_scale M a d T (pull u.σ ⊤ (c.parameter p)) x
  rw [Parameter.value_pull u]
  exact fun e => v (c.only p _ e)

include a in
theorem regular_iff_flat_along :
    Parameter.Regular u M (c.parameter p) ↔ FlatAlong u M p d :=
  ⟨flat_of_regular c u M d p,regular_of_flat_along c u M a d p⟩
end Oka.Grauert.Curve
