module

public import Oka.FormalFrameColumns

/-! Reduction of completed coordinates at a specified finite order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalFrame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower StalkRing CompletedAction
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
variable {M : SheafOfModules.{0} R} {n m : ℕ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable {I : Type} [Fintype I] (x : I → (under M).H q)
variable (h : Function.Bijective (FrameDomain.matrix u q c p x))
variable (hp : p ∈ V) (s : GlobalFrame.Stable u q c d x V)

def truncate (D : Thickening S B) (p : Y) (P : Ideals S) (n : ℕ)
    (z : I → baseRing D p P) :
    let _ := StalkRing.ring D p
    I → stalk S p ⧸ P p ^ n :=
  let _ := StalkRing.ring D p
  fun i => AdicCompletion.evalₐ (P p) n (z i)

theorem at_order (z : I → baseRing D p P) (n : ℕ) :
    let _ := StalkRing.ring D p
    ∃ y : I → stalk S p, truncate D p P n z = TraceFrame.modIdeal (P p ^ n) I y ∧
      ev u q p d M l n (equiv u q c p d l a b hf hM x h z) =
        send u q p d P M n (TraceFrame.evaluate u q p x y) := by
  let _ := StalkRing.ring D p
  let _ := onThreads u q p d l M
  let e := TraceFrame.basis u q c p hf x h
  obtain ⟨y,g,t⟩ := vector_repr (P p) e z n
  refine ⟨y,funext fun i => (g i).eval,?_⟩
  change TraceTower.compare u q p d M l n ((vector (P p) e z).val n) = _
  rw [t]
  rfl

def stableEquiv :
    let _ := onThreads u q p d l M
    (I → baseRing D p P) ≃ₗ[baseRing D p P] threads u q p d M l :=
  equiv u q c p d l a b hf hM x (FrameDomain.matrix_of_frame u q c p x hp s.1)

theorem projection (z : I → baseRing D p P) (n : ℕ) :
    ev u q p d M l n (stableEquiv u q c p d l a b hf hM x hp s z) =
      TraceFrame.atLevel u q c p d l hf x hp s n (truncate D p P n z) := by
  let _ := StalkRing.ring D p
  obtain ⟨y,g,t⟩ := at_order u q c p d l a b hf hM x
    (FrameDomain.matrix_of_frame u q c p x hp s.1) z n
  rw [g,TraceFrame.atLevel_apply]
  exact t
end Oka.Grauert.FormalFrame
