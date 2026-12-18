module

public import Oka.ProjectiveFamilyExtension
public import Oka.SphereIdeal
public import Oka.CurveClosedSemicontinuity

/-! A coherent ideal of a finite set placed on a single fibre, regular over the whole base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace
variable (b : Base) (D : Set Sphere) {p : Base} {U V : Opens Total}


scoped instance compactLocal : LocallyCompactSpace Total := totalOpen.isOpen.locallyCompactSpace

abbrev locus := slice b '' D

abbrev J := A.vanishingIdeal (locus b D)

abbrev inc : J b D ⟶ structureModule := (A.ideal (locus b D)).ι

abbrev reduction (p : Base) := Parameter.fibre family (J b D) (plane.parameter p)

abbrev operator (p : Base) := Parameter.times (unthick A) (J b D) (z p)

theorem coherent_J (hD : D.Finite) : Coherent A.R (J b D) :=
  totalAtlas.ideal_coherent (totalAtlas.analytic_finite (hD.image (slice b)))

theorem regular_J (p : Base) : Parameter.Regular family (J b D) (plane.parameter p) :=
  regular_submodule (inc b D) p

theorem supported_J : ProperSupport π (J b D) :=
  properSupport_of_proper proper _

theorem locus_eq (x : Total) (hx : x ∈ locus b D) : π x = b := by
  obtain ⟨y,_,rfl⟩ := hx
  rfl

/-- Multiplication by t-b factors through the ideal. -/
def into : structureModule ⟶ J b D where
  val := {
    app := fun U => ModuleCat.ofHom (X := structureModule.val.obj U) (Y := (J b D).val.obj U)
      ((action (Parameter.times (unthick A) structureModule (z b)) U.unop).codRestrict
        ((A.ideal (locus b D)).obj U) fun s x hx => by
          change A.ev x (ρ A.R (le_top (a := U.unop)) (z b) * (show Coeff A.R U.unop from s)) = 0
          rw [map_mul,z_value,show x.val.val.2 = b.val from congrArg Subtype.val
            (locus_eq b D _ hx),sub_self,zero_mul])
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact Subtype.ext (action_res (Parameter.times (unthick A) structureModule (z b)) i.unop.le s) }

theorem into_inc : into b D ≫ inc b D =
    Parameter.times (unthick A) structureModule (z b) := by ext; rfl

theorem inc_into : inc b D ≫ into b D = operator b D b := by ext; rfl

theorem mono_into : Mono (into b D) := by
  have hm : Mono (into b D ≫ inc b D) := by rw [into_inc]; exact regular b
  exact mono_of_mono _ (inc b D)

end Oka.Grauert.ProjectiveFamily
