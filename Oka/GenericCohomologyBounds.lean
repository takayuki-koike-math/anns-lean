module

public import Oka.GenericCohomologyConstructible
public import Oka.AnalyticSpaceCohomologyNumbers

/-! A common bound for all degrees over compact parameter sets and constructibility of the Euler characteristic. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Generic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing StalkModule RegularSequence RelativeFlatness AnalyticSets Constructible
open scoped ENat
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y} {M : SheafOfModules.{0} X.R}
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y} {y : Y} {q n r : ℕ}
variable {E F : Set Y} {U : Opens Y}

theorem compact_fibre (h : ProperSupport f.base M) (y : Y) :
    IsCompact (moduleSupport (restriction f M y)) := by
  have a := BaseChange.proper_module (FibreProduct.canonical f (pointIn y)) h
  have w := a.compact (isCompact_univ (X := pt.carrier))
  rw [preimage_univ,inter_univ] at w
  exact w

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem high (y : Y) : ∃ n, ∀ q ≥ n, numbers f M y q = 0 :=
  number_bound (compact_fibre h y) (BaseChange.coherent_pull _ m)

theorem compact_high {K : Set Y} (c : IsCompact K) :
    ∃ n, ∀ y ∈ K, ∀ q ≥ n, numbers f M y q = 0 := by
  have e : ∀ᶠ q in atTop, ∀ p ∈ numbers f M '' K, p q = 0 := by
    apply (finite_profiles h m c).eventually_all.mpr
    rintro _ ⟨y,_,rfl⟩
    exact eventually_atTop.2 (high h m y)
  obtain ⟨n,w⟩ := eventually_atTop.1 e
  exact ⟨n,fun y hy q l => w q l _ ⟨y,hy,rfl⟩⟩

theorem compact_vanishing {K : Set Y} (c : IsCompact K) :
    ∃ n, ∀ y ∈ K, ∀ q ≥ n, Subsingleton ↥(group f M q y) := by
  obtain ⟨n,u⟩ := compact_high h m c
  exact ⟨n,fun y t q b => (number_zero (compact_fibre h y)
    (BaseChange.coherent_pull _ m) q).mp (u y t q b)⟩

theorem euler :
    Stratified Y (fun y => chi (fibreSpace f y) (restriction f M y)) :=
  (stratified h m).map Curve.alternating

theorem dimensions (q : ℕ) : Stratified Y (dimension f M q) :=
  (stratified h m).map (fun a => a q)

theorem isomorphic {y z : Y} (e : numbers f M y = numbers f M z) (q : ℕ) :
    Nonempty (↥(group f M q y) ≃ₗ[ℂ] ↥(group f M q z)) := by
  let _ := fibre_finite f M q y h m
  let _ := fibre_finite f M q z h m
  exact ⟨LinearEquiv.ofFinrankEq _ _ (congrFun e q)⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Generic
