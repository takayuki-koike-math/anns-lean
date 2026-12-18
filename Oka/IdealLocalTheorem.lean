module

public import Oka.IdealLocalComparison

/-! Base change across closed immersions: if the fibre comparison is onto and the coefficients are flat along the zero set then the quotient commutes with higher direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect FlatFamily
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
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}

variable (l : Local P) (flat : ∀ y ∈ zeros P, FlatAlong u M y d)
variable (surj : ∀ y ∈ zeros P, Function.Surjective (FlatFamily.beta u M c a b q y))
include a b hf hM hr l flat surj

theorem local_presents (hN : Coherent R N) (h : Presents d (pulled u P) v) :
    Presents c P (higher u q v) :=
  (presents_iff c).mpr fun p =>
    local_at u q c p d a b hf hM hr hN l h (flat p) (surj p)

theorem local_iso (hN : Coherent R N) (h : Presents d (pulled u P) v) :
    IsIso (comparison u q c d b l (h.kills d)) := by
  have r := grauert_on_support u a b hf hM q
  exact (l.presents_iff D c r.1 (comparison_comm u q c d b l (h.kills d))).mp
    (local_presents u q c d a b hf hM hr l flat surj hN h)

theorem local_proj :
    Presents c P (higher u q (proj d (pulled u P) M)) :=
  local_presents u q c d a b hf hM hr l flat surj
    ((l.pulled u).coherent T d hM) ((l.pulled u).presents T d hM.1)
end Oka.Grauert.IdealFamily
