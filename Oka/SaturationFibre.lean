module

public import Oka.SaturationPowers
public import Oka.SaturationLeray

/-! The closure condition can be expressed entirely on the actual infinitesimal fibres, for arbitrary point sets, without any choice of compatible lifts. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre FormalLifts
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)

variable [T2Space X] [T2Space Y] (a : Atlas A) (b : Atlas B)
variable (P : Classes u q M) (x : (under M).H q) (Z : Set Y)

def FibreApprox : Prop := ∀ n : Z → ℕ, ∃ z ∈ P, ∀ y : Z,
  FormalLifts.restrict u q c y.val a b M (n y) z =
    FormalLifts.restrict u q c y.val a b M (n y) x

variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)
include hf hM

theorem fibre_approx :
    FibreApprox u q c a b P x Z ↔
      Approximable D c (onBase u q P) (edge u q M x) Z := by
  constructor
  · intro h n
    choose k hk using fun y : Z => into_power u c y.val a b hf hM (n y)
    obtain ⟨z,hz,e⟩ := h k
    exact ⟨edge u q M z,⟨z,hz,rfl⟩,fun y => hk y q x z (e y)⟩
  intro h n
  obtain ⟨_,⟨z,hz,rfl⟩,e⟩ := h n
  exact ⟨z,hz,fun y => from_power u q c y.val a b x z (n y) (e y)⟩
end Oka.Grauert.Saturation
