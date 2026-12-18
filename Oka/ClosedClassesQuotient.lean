module

public import Oka.ClosedClassesCriterion

/-! The actual restriction on cohomology over a Stein base is surjective, and induces the quotient isomorphism over the ring of global sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {l m : List (Coeff S ⊤)} {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (H : IsStein B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))
variable (l : List (Coeff S ⊤))
include a b H hf hM
variable (k : ∀ p, Vanishes D l p → FlatAlong u M p d)
variable (t : ∀ p, Vanishes D l p → Function.Surjective (FlatFamily.beta u M c a b q p))
include k t hr

theorem exact :
    let _ := over u q M
    let _ := over u q (Q u M l)
    Function.Surjective (mapH u q (out u M l)) ∧
    LinearMap.ker (mapH u q (out u M l)) = multiples u q M l :=
  (sections_iff u q a b H hf hM l).mp (isIso u q c d a b hf hM hr l k t)

def quotient :
    let _ := over u q M
    let _ := over u q (Q u M l)
    ((under M).H q ⧸ multiples u q M l) ≃ₗ[Coeff S ⊤] (under (Q u M l)).H q := by
  let _ := over u q M
  let _ := over u q (Q u M l)
  have e := exact u q c d a b H hf hM hr l k t
  exact (Submodule.quotEquivOfEq _ _ e.2.symm).trans
    ((mapH u q (out u M l)).quotKerEquivOfSurjective e.1)

theorem quotient_mk (x : (under M).H q) :
    let _ := over u q M
    let _ := over u q (Q u M l)
    quotient u q c d a b H hf hM hr l k t (Submodule.Quotient.mk x) =
      Sheaf.H.map (Canonical.mapAb (out u M l)) q x := by
  let _ := over u q M
  let _ := over u q (Q u M l)
  rw [quotient,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl
end Oka.Grauert.ClosedChange
