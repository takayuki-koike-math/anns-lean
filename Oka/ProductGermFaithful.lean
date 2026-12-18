module

public import Oka.ProductGermSwap
public import Oka.ProductGermFlat
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Both projections from a possibly singular analytic product are faithfully flat on all their stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProductGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm Cartesian
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable (a : Atlas A) (b : Atlas B) {x : X} {y : Y}
variable {I J : Type} {f : X → ℂ} {g : Y → ℂ} {H : X × Y → ℂ}

theorem flat_fst (x : X) (y : Y) :
    let _ := (fst a b x y).toAlgebra
    Module.Flat (baseStalk A x) (P a b x y) := by
  let _ := (fst a b x y).toAlgebra
  let _ := (snd b a y x).toAlgebra
  have := flat_snd b a y x
  let e : P a b x y ≃ₐ[baseStalk A x] P b a y x :=
    AlgEquiv.ofRingEquiv (f := swapEquiv a b x y) (swap_fst a b x y)
  exact Module.Flat.of_linearEquiv e.toLinearEquiv

theorem faithful_snd (x : X) (y : Y) :
    let _ := (snd a b x y).toAlgebra
    Module.FaithfullyFlat (baseStalk B y) (P a b x y) := by
  let _ := (snd a b x y).toAlgebra
  let _ : IsLocalRing (baseStalk B y) := StalkRing.isLocal (unthick B) b y
  let _ : IsLocalRing (P a b x y) :=
    StalkRing.isLocal (unthick (product a b)) (Cartesian.atlas a b) (x,y)
  let _ : IsLocalHom (algebraMap (baseStalk B y) (P a b x y)) :=
    Flatness.local_hom (liftReduced (sndMap a b)) (x,y) (Cartesian.atlas a b) b
  have := flat_snd a b x y
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

theorem faithful_fst (x : X) (y : Y) :
    let _ := (fst a b x y).toAlgebra
    Module.FaithfullyFlat (baseStalk A x) (P a b x y) := by
  let _ := (fst a b x y).toAlgebra
  let _ : IsLocalRing (baseStalk A x) := StalkRing.isLocal (unthick A) a x
  let _ : IsLocalRing (P a b x y) :=
    StalkRing.isLocal (unthick (product a b)) (Cartesian.atlas a b) (x,y)
  let _ : IsLocalHom (algebraMap (baseStalk A x) (P a b x y)) :=
    Flatness.local_hom (liftReduced (fstMap a b)) (x,y) (Cartesian.atlas a b) a
  have := flat_fst a b x y
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom
end Oka.Grauert.ProductGerm
