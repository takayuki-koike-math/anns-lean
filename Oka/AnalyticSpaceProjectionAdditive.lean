module

public import Oka.AnalyticSpaceProjectionIdentity
public import Oka.DerivedAdditive

/-! Additivity for tensor coefficients, inverse image, and actual derived direct images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor BaseChange


namespace Projection
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y}
variable {N N' : SheafOfModules.{0} Y.R} {M : SheafOfModules.{0} X.R} (q : ℕ)

theorem additive (M : SheafOfModules.{0} X.R) : (Tensor.right M).Additive where
  map_add := by
    intro A B a b
    apply Tensor.ext
    intro U s t
    change action (Tensor.map (a+b) (𝟙 M)) U (Tensor.pair s t) =
      action (Tensor.map a (𝟙 M)) U (Tensor.pair s t) +
      action (Tensor.map b (𝟙 M)) U (Tensor.pair s t)
    rw [map_pair,map_pair,map_pair]
    exact add_pair (action a U s) (action b U s) _

theorem pull_additive (f : X ⟶ Y) : (pull f).Additive :=
  let _ := preservesBinaryBiproducts_of_preservesBinaryCoproducts (pull f)
  (pull f).additive_of_preservesBinaryBiproducts

theorem image_additive (f : X ⟶ Y) (q : ℕ) : (image f q).Additive :=
  Horseshoe.derived_additive (direct f.lift.σ) q

theorem target_additive (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) :
    (pull f ⋙ Tensor.right M ⋙ image f q).Additive := by
  let _ := additive M
  let _ := pull_additive f
  let _ := image_additive f q
  infer_instance

section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
variable {F H : C ⥤ D} (η : F ⟶ H) {A B J : C}
variable (a : J ⟶ A) (i : A ⟶ J) (b : J ⟶ B) (j : B ⟶ J)
variable (d : a ≫ i + b ≫ j = 𝟙 J)
include d

theorem mono_of_sum [F.Additive] [Mono (η.app A)] [Mono (η.app B)] : Mono (η.app J) := by
  constructor
  intro T u v e
  have t {K : C} [Mono (η.app K)] (r : J ⟶ K) : u ≫ F.map r = v ≫ F.map r := by
    rw [← cancel_mono (η.app K),Category.assoc,η.naturality,← Category.assoc,e,
      Category.assoc,← η.naturality,← Category.assoc]
  have z := congrArg (fun r => F.map r) d
  rw [F.map_add,F.map_comp,F.map_comp,F.map_id] at z
  rw [← Category.comp_id u,← Category.comp_id v,← z,Preadditive.comp_add,
    Preadditive.comp_add,← Category.assoc,← Category.assoc u,t a,t b,Category.assoc,Category.assoc]

theorem epi_of_sum [H.Additive] [Epi (η.app A)] [Epi (η.app B)] : Epi (η.app J) := by
  constructor
  intro T u v e
  have t {K : C} [Epi (η.app K)] (r : K ⟶ J) : H.map r ≫ u = H.map r ≫ v := by
    rw [← cancel_epi (η.app K),← Category.assoc,← η.naturality,Category.assoc,e,
      ← Category.assoc,η.naturality,Category.assoc]
  have z := congrArg (fun r => H.map r) d
  rw [H.map_add,H.map_comp,H.map_comp,H.map_id] at z
  rw [← Category.id_comp u,← Category.id_comp v,← z,Preadditive.add_comp,
    Preadditive.add_comp,Category.assoc,Category.assoc _ _ u,t i,t j,Category.assoc,Category.assoc]
end
end Projection
end Oka.Grauert.AnalyticSpace
