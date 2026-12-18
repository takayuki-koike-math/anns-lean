module

public import Oka.AnalyticGermPull
public import Oka.AnalyticComposition
public import Oka.GermFamilyUnique
public import Oka.HolomorphicDirect

/-! Morphisms from a reduced space are determined by their point maps, including maps into nilpotent thickenings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {x : X} {y : Y} {U V W : Opens X}
variable {f g : X → ℂ} {r s : stalk A.R x}
variable {j : TopCat.of X ⟶ TopCat.of Y} {I J : Type}

theorem map_ext (u v : Grauert.Map A B j) : u = v := by
  have e : u.ringMap = v.ringMap :=
    GermFamily.ext fun _ s => A.ext fun y => (u.ev s y).trans (v.ev s y).symm
  cases u
  cases v
  congr

variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} (D : Thickening S B)

/-- The lift from a reduced space into a thickening through the reduction. -/
def fromReduced (u : Grauert.Map A B j) : Layers.Lift (unthick A) D u where
  σ := D.π ≫ u.ringMap
  square _ _ := rfl

theorem lift_unique {u : Grauert.Map A B j} (w : Layers.Lift (unthick A) D u) :
    w = fromReduced D u := by
  have e : w.σ = (fromReduced D u).σ :=
    GermFamily.ext fun U s => w.square U s
  cases w
  unfold fromReduced at *
  simp only [Layers.Lift.mk.injEq]
  exact e

abbrev constArrow (X : Type) [TopologicalSpace X] (y : Y) :
    TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom ⟨fun _ => y,continuous_const⟩

def constMap (a : Atlas A) (B : Functions Y) (y : Y) :
    Grauert.Map A B (constArrow X y) := by
  apply Grauert.Map.ofPull
  intro U s
  refine ⟨ρ A.R le_top (a.scalars (sectionFn B U s y)),fun z => ?_⟩
  rw [A.res,a.ev_scalars]
  exact sectionFn_apply s z.property

theorem onStalk_comp {k : TopCat.of Y ⟶ TopCat.of Z}
    (u : Grauert.Map A B j) (v : Grauert.Map B C k) (x : X)
    (r : baseStalk C (k (j x))) :
    onStalk (u.comp v) x r = onStalk u x (onStalk v (j x) r) :=
  (liftReduced u).comp_stalk (liftReduced v) x r

theorem onStalk_id (r : baseStalk A x) : onStalk (Grauert.Map.id A) x r = r := by
  obtain ⟨f,h⟩ := represents r
  exact (Rep.pull (Grauert.Map.id A) (x := x) h).unique h
end Oka.Grauert.AnalyticGerm
