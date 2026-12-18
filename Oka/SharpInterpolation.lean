module

public import Oka.SharpPower
public import Oka.NullUniform

/-! Ring-valued jets, with arbitrary order at each point of a closed discrete subset of a Stein space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening StalkModule JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤)
variable {E : Set Y} (d : Remmert.Isolated E) (n : E → ℕ)
variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
variable (H : IsStein B) (hs : Coherent S (SheafOfModules.unit S))

include c b H hs d

theorem interpolate (a : ∀ y : E, stalk S y.val) :
    ∃ g : Coeff S ⊤, ∀ y : E, global S y.val g - a y ∈ maximal D y.val ^ n y := by
  obtain ⟨g,hg⟩ := jets D c b hs H d n (fun y => unitEquiv c _ (a y))
  refine ⟨g,fun y => (unitEquiv_power D c (n y) _).mp ?_⟩
  let _ := structureAt c (SheafOfModules.unit S) y.val
  rw [map_sub,unitEquiv_global]
  exact hg y

theorem interpolate_on {Z : Set Y} (hz : AnalyticSubset B Z)
    (a : ∀ y : E, stalk S y.val)
    (ha : ∀ y : E, ∃ (V : Opens Y) (hv : y.val ∈ V) (v : Sec (sheaf D Z) V),
      StalkRing.germ S hv v.val = a y) :
    ∃ g ∈ zeroIdeal D Z, ∀ y : E, global S y.val g - a y ∈ maximal D y.val ^ n y := by
  let N := sheaf D Z
  let w : N ⟶ SheafOfModules.unit S := (vanishing D Z).ι
  choose V hv v he using ha
  obtain ⟨g,hg⟩ := jets D c b (coherent D b hs hz) H d n
    (fun y => ComplexStalk.germ c N (hv y) (v y))
  refine ⟨g.val,fun p hp => eval D g ⟨p,trivial⟩ hp,fun y => ?_⟩
  let _ := structureAt c (SheafOfModules.unit S) y.val
  apply (unitEquiv_power D c (n y) _).mp
  rw [map_sub,unitEquiv_global,← he,unitEquiv_germ]
  have k := FormalLifts.preserve c y.val (maximal D y.val) w (n := n y)
    (v := atPoint c N y.val g - ComplexStalk.germ c N (hv y) (v y)) (hg y)
  rw [map_sub,at_map,ComplexStalk.morph_germ] at k
  exact k

theorem interpolate_radical (f : J → Coeff S ⊤) (a : ∀ y : E, stalk S y.val)
    (ha : ∀ y, a y ∈ radicalAt D f y.val) :
    ∃ g ∈ vanishingIdeal D f, ∀ y : E, global S y.val g - a y ∈ maximal D y.val ^ n y := by
  refine interpolate_on D b c d n H hs (analytic D f) a fun y => ?_
  obtain ⟨V,_,hv,v,he⟩ := represent D f _ (ha y)
    (show y.val ∈ (⊤ : Opens Y) from trivial) b
  exact ⟨V,hv,v,he⟩
end Oka.Grauert.Nullstellensatz
