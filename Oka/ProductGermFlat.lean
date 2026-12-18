module

public import Oka.ProductGermExtension
public import Oka.JetFlatTensorCriterion
public import Oka.FlatnessLocal

/-! Flatness of the analytic product over its second factor, without smoothness of either factor. -/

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

theorem flat_snd (x : X) (y : Y) :
    let _ := (snd a b x y).toAlgebra
    Module.Flat (baseStalk B y) (P a b x y) := by
  let _ := (snd a b x y).toAlgebra
  let _ := (scalar a x).toAlgebra
  let _ := (scalar b y).toAlgebra
  let _ : IsLocalRing (baseStalk B y) := StalkRing.isLocal (unthick B) b y
  let _ : IsLocalRing (P a b x y) :=
    StalkRing.isLocal (unthick (product a b)) (Cartesian.atlas a b) (x,y)
  let _ : IsNoetherianRing (baseStalk B y) := StalkRing.reduced_noetherian b y
  let _ : IsNoetherianRing (P a b x y) :=
    StalkRing.reduced_noetherian (Cartesian.atlas a b) (x,y)
  let _ : IsLocalHom (algebraMap (baseStalk B y) (P a b x y)) :=
    Flatness.local_hom (liftReduced (sndMap a b)) (x,y) (Cartesian.atlas a b) b
  apply JetFlat.of_tensor ℂ (S := baseStalk B y) (fst a b x y) (scalar_compat a b x y)
  · rw [← maximal_eq (unthick B) b y]
    exact dense a b x y
  intro n C _ α β e k t
  exact vanish_finset a b α β e _ k t Prod.snd Prod.fst
end Oka.Grauert.ProductGerm
