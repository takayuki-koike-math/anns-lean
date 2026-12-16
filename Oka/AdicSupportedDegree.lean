module

public import Oka.AdicCohomologicalDimension

/-! The cohomological dimension at p depends only on the part of the prescribed support lying over p. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable {z w t : Coeff S ⊤}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (l : List (Coeff S ⊤))
variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hp : Only D l p) (hz : Vanishes D l p)


omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem AtMost.mono {Z W : Set X} (h : AtMost u q p Z) (e : W ⊆ Z) :
    AtMost u q p W := fun i hi N hN => h i hi N (hN.trans e)

include a b c l hf hp hz in
theorem on_support_fibre :
    AtMost u q p (moduleSupport M) ↔ AtMost u q p (moduleSupport M ∩ Fiber f p) := by
  constructor
  · exact fun h => AtMost.mono u q p h inter_subset_left
  intro h
  apply (dimension_iff u M q c p l a b hf hp hz 0).mpr
  intro i hi N e hN
  have hZ : moduleSupport (Q u N (mixed l 1)) ⊆ moduleSupport M ∩ Fiber f p :=
    fun x hx => ⟨e (support T N _ hx),overPoint u N p l a hp _ x hx⟩
  have he := Principal.off_stalk c p (h i hi _ hZ (coherent T N hN _))
  let v := fibreEquiv u N i c p l a hp 1
  exact ⟨fun _ _ => v.symm.injective (he.elim _ _)⟩

include a b c l hf hp hz in
theorem same_fibre (hk : ProperSupport f N)
    (e : moduleSupport M ∩ Fiber f p = moduleSupport N ∩ Fiber f p) :
    AtMost u q p (moduleSupport M) ↔ AtMost u q p (moduleSupport N) := by
  rw [on_support_fibre u M q c p l a b hf hp hz,
    on_support_fibre u N q c p l a b hk hp hz,e]
end Oka.Grauert.Adic
