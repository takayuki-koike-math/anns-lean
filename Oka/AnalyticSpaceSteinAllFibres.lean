module

public import Oka.AnalyticSpaceSteinFibreTest
public import Oka.AnalyticSpaceUnitInjective

/-! For a proper flat map to any complex space, one global function up to scalar on each analytic fibre is necessary and sufficient for being universally a Stein projection. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan


namespace SteinProjection
variable {X Y Z : AnalyticSpace} (f : X ⟶ Y) (h : IsProperMap f.base)
variable (l : ∀ x, BaseChange.FlatAt f x)

open BaseChange Cohomology

theorem surjective_of_fibres
    (a : ∀ y : Y, SteinProjection (pullback.snd f (pointIn y))) :
    Function.Surjective f.base := by
  intro y
  obtain ⟨w,e⟩ := (a y).onto star
  exact ⟨(pullback.fst f (pointIn y)).base w,
    (base_apply (FibreProduct.canonical f (pointIn y)).w w).trans (congrArg (pointIn y).base e)⟩

include h l
theorem of_fibres
    (a : ∀ y : Y, SteinProjection (pullback.snd f (pointIn y))) :
    SteinProjection f := by
  have b := UnitMap.mono_of_flat f (surjective_of_fibres f a) l
  have c : Epi (UnitMap.arrow f) := by
    apply (epi_iff_points _ (ProperImage.coherent f h).1).mpr
    intro y
    have e := fibre_unit f h y (structure_along f l y) (a y)
    change Epi ((BaseChange.pull (pointIn y)).map (Evaluated.unitMap f.lift.σ))
    infer_instance
  have := isIso_of_mono_of_epi (UnitMap.arrow f)
  exact iff_unit.mpr ⟨h,⟨asIso (UnitMap.arrow f)⟩⟩

theorem universal_of_fibres
    (a : ∀ y : Y, SteinProjection (pullback.snd f (pointIn y))) (k : Z ⟶ Y) :
    SteinProjection (pullback.snd f k) :=
  mixed (FibreProduct.canonical f k) (of_fibres f h l a) fun z =>
    Or.inr ⟨structure_along f l _,fibre_good f h _ (a (k.base z))⟩

theorem universal_iff_rank :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), SteinProjection (pullback.snd f k)) ↔
      ∀ y, hZero f y = 1 := by
  have e (y : Y) : SteinProjection (pullback.snd f (pointIn y)) ↔ hZero f y = 1 :=
    point_rank _ (BaseChange.pullback_proper _ _ h)
  exact ⟨fun u y => (e y).mp (u pt (pointIn y)),fun a _ k =>
    universal_of_fibres f h l (fun y => (e y).mpr (a y)) k⟩

theorem of_rank (a : ∀ y, hZero f y = 1) : SteinProjection f :=
  of_fibres f h l fun y => (point_rank _ (BaseChange.pullback_proper _ _ h)).mpr (a y)
end SteinProjection
end Oka.Grauert.AnalyticSpace
