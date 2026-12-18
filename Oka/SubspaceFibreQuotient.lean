module

public import Oka.SubspaceFibreTests

/-! With finitely generated vanishing ideal the quotient of cohomology by its ordinary product gives all sections of the restricted higher direct image. -/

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
variable (h : AnalyticSubset B E) (hs : Coherent S (SheafOfModules.unit S))

variable (fI : (zeroIdeal D E).FG)
include a b H hf hM h hs fI

theorem specialize_kernel :
    let _ := Saturation.over u q M
    let _ := onSection u q c M E
    LinearMap.ker (specialize u q c M E) = vanishingClasses u q M E := by
  let _ := Saturation.over u q M
  let _ := onSection u q c M E
  have t : Saturated (onBase u q (vanishingClasses u q M E)) := by
    rw [onBase_vanishing u q a b H hf hM]
    exact product_saturated D c H (grauert_on_support u a b hf hM q) fI
  ext x
  rw [LinearMap.mem_ker,specialize_zero u q c a b H hf hM h hs,
    show saturate (onBase u q (vanishingClasses u q M E)) = _ from t,
    in_onBase u q a b H hf hM]

def specializeEquiv :
    let _ := Saturation.over u q M
    let _ := onSection u q c M E
    ((under M).H q ⧸ vanishingClasses u q M E) ≃ₗ[Coeff S ⊤] Section u q c M E :=
  let _ := Saturation.over u q M
  let _ := onSection u q c M E
  (Submodule.quotEquivOfEq _ _ (specialize_kernel u q c a b H hf hM h hs fI).symm).trans
    ((specialize u q c M E).quotKerEquivOfSurjective (specialize_onto u q c a b H hf hM h))

theorem specializeEquiv_mk (x : (under M).H q) :
    let _ := Saturation.over u q M
    specializeEquiv u q c a b H hf hM h hs fI (Submodule.Quotient.mk x) =
      specialize u q c M E x := by
  let _ := Saturation.over u q M
  let _ := onSection u q c M E
  dsimp only
  rw [specializeEquiv,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
end Oka.Grauert.Restriction
