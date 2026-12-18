module

public import Oka.IdealBaseComparison

/-! The comparison is an isomorphism for any presentation of the quotient, in particular for the canonical quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk SiteSections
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
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}

variable (k : Global P) (flat : ∀ y ∈ zeros P, FlatAlong u M y d)
variable (surj : ∀ y ∈ zeros P, Function.Surjective (FlatFamily.beta u M c a b q y))

include a b hf hM hr flat surj in
theorem isIso (hN : Coherent R N) (h : Presents d (pulled u P) v) :
    IsIso (compare u q c d b k (h.kills d)) := by
  have r := grauert_on_support u a b hf hM q
  exact ((k.local D c hr b).presents_iff D c r.1 (compare_comm u q c d b k (h.kills d))).mp
    (higher_presents u q c d a b hf hM hr hN k h flat surj)

include a b hf hM hr flat surj k in
theorem canonical :
    Presents c P (higher u q (proj d (pulled u P) M)) := by
  have h := (k.local D c hr b).pulled u
  exact higher_presents u q c d a b hf hM hr (h.coherent T d hM) k
    (h.presents T d hM.1) flat surj

include a b hf hM hr flat surj k in
theorem all_powers (n : ℕ) :
    Presents c (power D P n) (higher u q (proj d (pulled u (power D P n)) M)) := by
  have e : zeros (power D P n) ⊆ zeros P := by
    intro y hy h
    apply hy
    let _ := StalkRing.ring D y
    change P y ^ n = ⊤
    rw [h,← Ideal.one_eq_top,one_pow,Ideal.one_eq_top]
  exact canonical u q c d a b hf hM hr (k.pow D n) (fun y hy => flat y (e hy))
    (fun y hy => surj y (e hy))
end Oka.Grauert.IdealFamily
