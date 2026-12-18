module

public import Oka.IsolatedChange

/-! The transition of coordinate systems on compatible classes is the levelwise comparison, also on the completed image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Isolated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W' : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X]
variable [T2Space Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)

variable {J : Ideal (stalk S p)} (W V' Z : Equations S p J) (hw : W.closedAt D) (hv : V'.closedAt D) (hz : Z.closedAt D)

def system :
    compatible u M q c p W ≃ₗ[ℂ] compatible u M q c p V' :=
  Tower.liftEquiv (rechart u q c p d a b hf W V' hw hv)
    (fun i n x => (down u q c p d a b hf W V' hw hv i n x).symm)

theorem system_apply (x : compatible u M q c p W) (n : ℕ) :
    (system u q c p d a b hf W V' hw hv x).val n =
      rechart u q c p d a b hf W V' hw hv n (x.val n) := rfl

theorem system_compare (x : LocalAdic.completion u M q c p J) :
    system u q c p d a b hf W V' hw hv (LocalAdic.onFibre u M q c p W a hw x) =
      LocalAdic.onFibre u M q c p V' a hv x := by
  apply Subtype.ext
  funext n
  obtain ⟨v,t⟩ := FormalComparison.represents D c p J (K := Parameter.image u M q) (z := x) n
  rw [system_apply,FormalComparison.on_rep u M q c p W a hw t,
    FormalComparison.on_rep u M q c p V' a hv t]
  exact change u q c p d a b hf W V' hw hv n (Submodule.Quotient.mk v)

variable [LocallyCompactSpace X] [SecondCountableTopology X]
  [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem agrees (z : compatible u M q c p W) :
    system u q c p d a b hf W V' hw hv z =
      fibreIndependence u M q c p W a b hf hM hw V' hv z := by
  obtain ⟨x,rfl⟩ := (fibre_formal_functions u M q c p W a b hf hM hw).surjective z
  exact (system_compare u q c p d a b hf W V' hw hv x).trans
    (fibre_independent u M q c p W a b hf hM hw V' hv x).symm
end Oka.Grauert.Isolated
