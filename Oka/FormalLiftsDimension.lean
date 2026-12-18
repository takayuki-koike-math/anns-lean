module

public import Oka.FormalLiftsObstruction

/-! Finite codimension is equivalent to finite support of the obstruction sheaf, and the codimension is the sum of the dimensions of its stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)
variable (hc : (D.map ⊤).comp c = b.scalars)

include a b H hf hM hk hN hc

theorem finite_iff :
    FiniteDimensional ℂ (quotientSpace u w q c) ↔ (locus u w q).Finite := by
  let _ := sectionsModule c (obstruction u w q)
  let e := quotientEquiv u w q c a b H hf hM hk hN
  refine Iff.trans ?_ (Leray.finite_sections_iff D c b hc H (coherent u w q a b hf hM hk hN))
  exact ⟨fun _ => Module.Finite.of_surjective e.toLinearMap e.surjective,
    fun _ => Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective⟩

theorem codimension {F : Set Y} (i : locus u w q ⊆ F) (he : F.Finite) :
    let _ := he.fintype
    Module.finrank ℂ (quotientSpace u w q c) =
      ∑ p : F, Module.finrank ℂ (G c (obstruction u w q) p.val) := by
  let _ := he.fintype
  let _ := sectionsModule c (obstruction u w q)
  exact (quotientEquiv u w q c a b H hf hM hk hN).finrank_eq.trans
    (Exceptional.length_sum c D b hc (coherent u w q a b hf hM hk hN) i he)

omit H in
theorem finite_obstruction {F : Set Y} (i : locus u w q ⊆ F) (d : Remmert.Isolated F) :
    FiniteDimensional ℂ (G c (obstruction u w q) p) :=
  Exceptional.finite c D b hc (coherent u w q a b hf hM hk hN) p
    ((d p).mono fun _ e h => e (i h))
end Oka.Grauert.FormalLifts
