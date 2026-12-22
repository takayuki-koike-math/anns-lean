module

public import Oka.HyperFibreSurvivor
public import Oka.CohomologyRowActive

/-! A stratified finite range contains all degrees of nonzero fibre hypercohomology, uniformly on compact sets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 104000
open AnalyticSpace BaseChange
attribute [local instance] Projection.pull_additive DerivedSections.additive Horseshoe.derived_additive
attribute [local instance] HasDerivedCategory.standard
open Row
variable {X Y : AnalyticSpace} {f : X ⟶ Y}
variable {K : CochainComplex.Plus (SheafOfModules.{0} X.R)} (l : ℤ) (y : Y)
open Hyper.Numeric Hyper.Pages
variable [K.obj.IsStrictlyGE l] (t : ProperTerms f K.obj)

def profileDegrees (H : ℤ → ℕ → ℕ) : Set ℤ :=
  (fun p : ℤ × ℕ => p.1 + p.2) '' {p | H p.1 p.2 ≠ 0}

theorem visible_degree {H : ℤ → ℕ → ℕ} {n q : ℤ} (h : visible H l (n-q) q) :
    n+l ∈ profileDegrees H :=
  ⟨(n-q+l,q.toNat),h.2,by dsimp; have := h.1; omega⟩

theorem profile_le {ι : Type} {c : ComplexShape ι}
    {J : HomologicalComplex (SheafOfModules.{0} X.R) c}
    (e : ProperTerms f J) (r : ι) (q : ℕ) :
    profile f J y r q ≤ dimension f (J.X r) q y := by
  unfold profile
  have a := FibreMap.homology_balance (J.sc r) (e.proper r) (e.coherent r) y q
  have b := FibreMap.nullity (J.sc r).g (e.proper r) (e.coherent r) y q
  exact (Nat.le.intro a).trans ((Nat.le_add_left _ _).trans_eq b)

include t

theorem degree_stratified : Constructible.Stratified Y (fun w => profileDegrees (profile f K.obj w)) :=
  t.stratified.map profileDegrees

theorem degree_compact {B : Set Y} (h : IsCompact B) :
    (⋃ w ∈ B, profileDegrees (profile f K.obj w)).Finite := by
  refine ((t.active_compact h).image (fun p : ℤ × ℕ => p.1 + p.2)).subset ?_
  intro n g
  obtain ⟨w,b,p,a,rfl⟩ := mem_iUnion₂.mp g
  refine ⟨p,mem_iUnion₂.mpr ⟨w,b,?_⟩,rfl⟩
  exact fun d => a (Nat.eq_zero_of_le_zero ((profile_le w t p.1 p.2).trans_eq d))

theorem degree_finite : (profileDegrees (profile f K.obj y)).Finite :=
  (degree_compact t (isCompact_singleton (x := y))).subset
    fun _ a => mem_iUnion₂.mpr ⟨y,rfl,a⟩

theorem outside_degree (n : ℤ) (h : n+l ∉ profileDegrees (profile f K.obj y)) :
    IsZero (fibreGroup f K y (n+l)) :=
  fibre_vanish l y t n (fun _ a => h (visible_degree l a))
end Oka.Grauert.AnalyticSpace.Cohomology
