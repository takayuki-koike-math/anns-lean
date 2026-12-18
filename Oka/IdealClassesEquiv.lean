module

public import Oka.IdealClassesExact
public import Oka.IdealClassesFinite

/-! Base-linear quotient isomorphism on the source cohomology, with the formula on representatives. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (H : IsStein B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}

variable (flat : ∀ y ∈ zeros P, FlatAlong u M y d)
variable (surj : ∀ y ∈ zeros P, Function.Surjective (FlatFamily.beta u M c a b q y))
include a b H hf hM hr flat surj

variable (l : Local P) (hN : Coherent R N) (h : Presents d (pulled u P) v)
include l hN h

def classEquiv :
    let _ := over u q M
    let _ := over u q N
    ((under M).H q ⧸ kernelClasses u q M (sections P)) ≃ₗ[Coeff S ⊤] (under N).H q := by
  let _ := over u q M
  let _ := over u q N
  have e := IdealFamily.exact u q c d a b H hf hM hr flat surj l hN h
  exact (Submodule.quotEquivOfEq _ _ e.2.symm).trans
    ((ClosedChange.mapH u q v).quotKerEquivOfSurjective e.1)

theorem classEquiv_mk (x : (under M).H q) :
    let _ := over u q M
    let _ := over u q N
    classEquiv u q c d a b H hf hM hr flat surj l hN h (Submodule.Quotient.mk x) =
      Sheaf.H.map (Canonical.mapAb v) q x := by
  let _ := over u q M
  let _ := over u q N
  rw [classEquiv,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl
end Oka.Grauert.IdealFamily

