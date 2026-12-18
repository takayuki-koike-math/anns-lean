module

public import Oka.FormalDetectionReflect

/-! A jet test for the columns on the trace of the original sheaf, with no base change hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalDetection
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
variable (hj : P p ≠ ⊤)

abbrev combine :
    let _ := onThreads u q p d l M
    (I → baseRing D p P) →ₗ[baseRing D p P] threads u q p d M l :=
  let _ := onThreads u q p d l M
  Fintype.linearCombination (baseRing D p P) (FormalFrame.generators u q p d l x)

include c a b hf hM hj

theorem test :
    (Function.Injective (combine u q p d l x) ↔ Function.Injective (TraceFrame.evaluate u q p x)) ∧
    (Function.Surjective (combine u q p d l x) ↔ Function.Surjective (TraceFrame.evaluate u q p x)) := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.isLocal D b p
  let _ := StalkRing.noetherian D b p
  let _ := onThreads u q p d l M
  let _ : Module.Finite (stalk S p) (TraceTower.H u.σ p M q) := TraceFamily.finite u q c p a b hf hM
  apply detects (P p) (TraceFrame.evaluate u q p x) (CompletedAction.equiv u q c p d l M a b hf hM)
    (FormalFrame.generators u q p d l x) _ hj
  intro i
  have e : TraceFrame.evaluate u q p x (Pi.single i 1) = TraceFrame.columns u q p x i :=
    (TraceFrame.evaluate_single u q p x i 1).trans (one_smul _ _)
  rw [e]
  exact CompletedAction.equiv_of u q c p d l M a b hf hM _

theorem basis :
    Function.Bijective (combine u q p d l x) ↔ Function.Bijective (FrameDomain.matrix u q c p x) :=
  let t := test u q c p d l a b hf hM x hj
  (and_congr t.1 t.2).trans (TraceFrame.bijective u q c p hf x)

theorem generating :
    Function.Surjective (combine u q p d l x) ↔ Function.Surjective (FrameDomain.matrix u q c p x) := by
  apply (test u q c p d l a b hf hM x hj).2.trans
  let e := TraceGerm.linear u.σ c p M hf q
  constructor
  · intro t y
    obtain ⟨z,hz⟩ := t (e y)
    exact ⟨z,e.injective ((TraceFrame.linear u q c p hf x z).trans hz)⟩
  · intro t y
    obtain ⟨w,rfl⟩ := e.surjective y
    obtain ⟨z,rfl⟩ := t w
    exact ⟨z,(TraceFrame.linear u q c p hf x z).symm⟩
end Oka.Grauert.FormalDetection
