module

public import Oka.SubspaceFinite
public import Oka.SaturationTests

/-! Over a Stein base every section of a restricted higher direct image of a proper-on-support map is supplied by an actual cohomology class. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Oka.Grauert.Nullstellensatz Saturation
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) {Z E : Set Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)

abbrev Section (M : SheafOfModules.{0} R) (E : Set Y) :=
  Sec (sheaf D c (Parameter.image u M q) E) ⊤

abbrev onSection (M : SheafOfModules.{0} R) (E : Set Y) :
    Module (Coeff S ⊤) (Section u q c M E) :=
  scalarsOnSections D c (Parameter.image u M q) E

def specialize (M : SheafOfModules.{0} R) (E : Set Y) :
    let _ := Saturation.over u q M
    let _ := onSection u q c M E
    (under M).H q →ₗ[Coeff S ⊤] Section u q c M E := by
  let _ := Saturation.over u q M
  let _ := onSection u q c M E
  exact (action (unit D c (Parameter.image u M q) E) ⊤).comp (edge u q M)

abbrev vanishingClasses (M : SheafOfModules.{0} R) (E : Set Y) : Classes u q M :=
  let _ := Saturation.over u q M
  zeroIdeal D E • (⊤ : Classes u q M)

include a b H hf hM

theorem specialize_onto (h : AnalyticSubset B E) : Function.Surjective (specialize u q c M E) := by
  intro t
  obtain ⟨s,hs⟩ := extend D c H h (grauert_on_support u a b hf hM q) t
  obtain ⟨z,rfl⟩ := (show Function.Surjective (edge u q M) from (leray u q a b H hf hM).surjective) s
  exact ⟨z,hs⟩

theorem onBase_vanishing (E : Set Y) :
    onBase u q (vanishingClasses u q M E) = vanishingProduct D (Parameter.image u M q) E := by
  let _ := Saturation.over u q M
  have e : Function.Surjective (edge u q M) := (leray u q a b H hf hM).surjective
  unfold onBase vanishingClasses vanishingProduct
  rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr e]
end Oka.Grauert.Restriction
