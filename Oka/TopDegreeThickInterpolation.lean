module

public import Oka.TopDegreeStabilization
public import Oka.DiscreteSupportProduct
public import Oka.JetInterpolationDiscrete

/-! Simultaneous interpolation in actual thick fibres at orders varying along a closed discrete set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 140000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

abbrev thickValues (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) {E : Set Y} (r : E → ℕ) :=
  ∀ y : E, ↥(thickGroup f M q y.val (r y))

def toStalk (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y) :
    ↥(Cohomology.H X M q) →ₗ[ℂ] G Y.scalars ((image f q).obj M) y :=
  (globalMap Y.scalars y ((image f q).obj M)).comp (edge f M q)

def toThick (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) {E : Set Y} (r : E → ℕ) :
    ↥(Cohomology.H X M q) →ₗ[ℂ] thickValues f M q r :=
  LinearMap.pi fun y => (thickBeta f M q y.val (r y)).comp (toStalk f M q y.val)

open AnalyticDimension
variable {n d : ℕ} {y : Y} {E : Set Y}
variable (S : IsStein Y.A) (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (t : Remmert.Isolated E)
variable (b : ∀ y ∈ E, Bounded X.A (moduleSupport M ∩ Fiber f.base y) q)

include S h m t

theorem stalk_jets (r : E → ℕ) (u : ∀ y : E, G Y.scalars ((image f q).obj M) y.val) :
    ∃ x : ↥(Cohomology.H X M q), ∀ y : E,
      FormalLifts.InPower Y.scalars y.val (maximal Y.T y.val) ((image f q).obj M)
        (r y) (toStalk f M q y.val x - u y) := by
  obtain ⟨s,e⟩ := JetInterpolation.jets Y.T Y.scalars Y.atlas (on_support f h m q) S t r u
  obtain ⟨x,w⟩ := (bijective_edge S h m q).2 s
  refine ⟨x,fun y => ?_⟩
  have z : toStalk f M q y.val x =
      JetInterpolation.atPoint Y.scalars ((image f q).obj M) y.val s :=
    congrArg (globalMap Y.scalars y.val ((image f q).obj M)) w
  rw [z]
  exact e y

theorem prescribe_maps (r : E → ℕ)
    {L : E → Type} [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    (a : ∀ y : E, G Y.scalars ((image f q).obj M) y.val →ₗ[ℂ] L y)
    (s : ∀ y, Function.Surjective (a y))
    (k : ∀ y x, FormalLifts.InPower Y.scalars y.val (maximal Y.T y.val)
      ((image f q).obj M) (r y) x → a y x = 0) :
    Function.Surjective (LinearMap.pi fun y => (a y).comp (toStalk f M q y.val)) := by
  intro v
  choose u l using fun y => s y (v y)
  obtain ⟨x,w⟩ := stalk_jets S h m t r u
  refine ⟨x,funext fun y => ?_⟩
  have e := k y _ (w y)
  rw [map_sub,sub_eq_zero] at e
  exact e.trans (l y)

include b

theorem thick_interpolate (r : E → ℕ) : Function.Surjective (toThick f M q r) :=
  prescribe_maps S h m t (fun y => r y + 1)
    (L := fun y => ↥(thickGroup f M q y.val (r y))) (fun y => thickBeta f M q y.val (r y))
    (fun y => (thick_data h m (b y y.property) (r y)).1)
    (fun y x => ((thick_data h m (b y y.property) (r y)).2 x).mpr)
end Oka.Grauert.AnalyticSpace.TopDegree
