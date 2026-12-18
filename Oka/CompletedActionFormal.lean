module

public import Oka.CompletedActionLinear

/-! Formal functions over the completed local ring, for the trace module and the actual direct-image stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CompletedAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)
variable (M : SheafOfModules.{0} R) {n m : ℕ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)

def equiv :
    let _ := StalkRing.ring D p
    let _ := onThreads u q p d l M
    completion u q p M P ≃ₗ[baseRing D p P] threads u q p d M l :=
  let _ := StalkRing.ring D p
  let _ := onThreads u q p d l M
  LinearEquiv.ofBijective (comparison u q p d l M) (TraceFormal.formal_functions u q c p d a b hf hM l)

theorem agrees (x : completion u q p M P) :
    equiv u q c p d l M a b hf hM x = TraceFormal.equiv u q c p d a b hf hM l x := rfl

theorem equiv_of (x : TraceTower.H u.σ p M q) :
    equiv u q c p d l M a b hf hM (TraceTower.of u q p M P x) = into u q p d M l x :=
  map_of u q p d l M x

def stalkEquiv :
    let _ := StalkRing.ring D p
    let _ := StalkModule.structureAt c (Parameter.image u M q) p
    let _ := onThreads u q p d l M
    AdicCompletion (P p) (Adic.E u q c p M) ≃ₗ[baseRing D p P] threads u q p d M l :=
  let _ := StalkRing.ring D p
  let _ := StalkModule.structureAt c (Parameter.image u M q) p
  let _ := onThreads u q p d l M
  (AdicCompletion.congr (P p) (TraceFormal.linear u q c p hf)).trans
    (equiv u q c p d l M a b hf hM)

theorem stalk_of (x : Adic.E u q c p M) :
    stalkEquiv u q c p d l M a b hf hM (LocalAdic.toCompletion u M q c p (P p) x) =
      into u q p d M l (SupportTrace.equiv u.σ c p M hf q x) := by
  change equiv u q c p d l M a b hf hM (TraceFormal.transport u q c p hf P (LocalAdic.toCompletion u M q c p (P p) x)) = _
  rw [TraceFormal.transport_of,equiv_of]
end Oka.Grauert.CompletedAction
