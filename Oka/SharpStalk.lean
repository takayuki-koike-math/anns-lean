module

public import Oka.JetInterpolationEquation
public import Oka.GeneratorLocus

/-! The module stalk of the structure sheaf is the local ring, with its actual scalar action. -/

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

abbrev unitMap (p : Y) :=
  let _ := structureAt c (SheafOfModules.unit S) p
  LinearMap.toSpanSingleton (stalk S p) (ComplexStalk.G c (SheafOfModules.unit S) p)
    (atPoint c (SheafOfModules.unit S) p (1 : Coeff S ⊤))

theorem unitMap_germ (hp : p ∈ U) (a : Coeff S U) :
    unitMap c p (StalkRing.germ S hp a) = ComplexStalk.germ c (SheafOfModules.unit S) hp a := by
  let N := SheafOfModules.unit S
  change act (StalkRing.germ S hp a) (ComplexStalk.germ c N (show p ∈ (⊤ : Opens Y) from trivial) (1 : Coeff S ⊤)) = _
  rw [← ComplexStalk.at_res c le_top hp, act_germ]
  change ComplexStalk.germ c N hp (a * ρ S le_top 1) = _
  rw [map_one,mul_one]

theorem unitMap_bijective (p : Y) : Function.Bijective (unitMap c p) := by
  let _ := structureAt c (SheafOfModules.unit S) p
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨U,_,hu,a,rfl⟩ := StalkRing.repr x (show p ∈ (⊤ : Opens Y) from trivial)
    rw [unitMap_germ c,LocalRank.unit_zero] at hx
    exact hx
  · intro y
    obtain ⟨U,_,hu,a,rfl⟩ := ComplexStalk.repr y (show p ∈ (⊤ : Opens Y) from trivial)
    exact ⟨_,unitMap_germ c hu a⟩

def unitEquiv (p : Y) :=
  let _ := structureAt c (SheafOfModules.unit S) p
  LinearEquiv.ofBijective _ (unitMap_bijective c p)
end Oka.Grauert.Nullstellensatz
