module

public import Oka.AnalyticStalkValue

/-! The stalk is a local ring. Its maximal ideal consists of exactly the germs vanishing at the point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B)


include D in
theorem nontrivial (p : Y) : Nontrivial (stalk S p) := by
  refine nontrivial_of_ne 0 1 ?_
  intro h
  have e := congrArg (eval D p) h
  rw [map_zero,map_one] at e
  exact zero_ne_one e

theorem unit_iff (b : Atlas B) (x : stalk S p) :
    IsUnit x ↔ eval D p x ≠ 0 := by
  refine ⟨fun h => (h.map (eval D p)).ne_zero,?_⟩
  obtain ⟨V,_,hv,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [eval_germ]
  intro h
  obtain ⟨W,i,hw,t,he⟩ := ComplexStalk.inverse_local D b hv s h
  have k : germ S hw t * germ S hv s = 1 := by
    rw [← restrict S i hw s,← map_mul,he,map_one]
  let _ := ring D p
  exact ⟨⟨_,germ S hw t,(mul_comm _ _).trans k,k⟩,rfl⟩

include D in
theorem isLocal (b : Atlas B) (p : Y) : IsLocalRing (stalk S p) := by
  have := nontrivial D p
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  by_cases h : eval D p x = 0
  · exact Or.inr ((unit_iff D b _).mpr (by rw [map_sub,h,map_one,sub_zero]; exact one_ne_zero))
  exact Or.inl ((unit_iff D b _).mpr h)

abbrev maximal (p : Y) : Ideal (stalk S p) := RingHom.ker (eval D p)

theorem mem_maximal (x : stalk S p) : x ∈ maximal D p ↔ eval D p x = 0 := Iff.rfl

theorem maximal_eq (b : Atlas B) (p : Y) :
    let _ := ring D p
    let _ := isLocal D b p
    maximal D p = IsLocalRing.maximalIdeal (stalk S p) :=
  let _ := ring D p
  let _ := isLocal D b p
  IsLocalRing.ker_eq_maximalIdeal (eval D p) (eval_surjective D b p)

theorem jacobson (b : Atlas B) (p : Y) :
    let _ := ring D p
    maximal D p = (⊥ : Ideal (stalk S p)).jacobson := by
  let _ := ring D p
  let _ := isLocal D b p
  exact (maximal_eq D b p).trans (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).symm
end Oka.Grauert.StalkRing
