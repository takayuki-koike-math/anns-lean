module

public import Oka.FormalFrameCompletion

/-! A frame of the higher direct image gives a free frame of every adic tower. -/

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

def equiv :
    let _ := StalkRing.ring D p
    let _ := onThreads u q p d l M
    (I → baseRing D p P) ≃ₗ[baseRing D p P] threads u q p d M l :=
  let _ := StalkRing.ring D p
  let _ := onThreads u q p d l M
  (vector (P p) (TraceFrame.basis u q c p hf x h)).trans
    (CompletedAction.equiv u q c p d l M a b hf hM)

theorem constant (y : I → stalk S p) :
    let _ := StalkRing.ring D p
    equiv u q c p d l a b hf hM x h (fun i => AdicCompletion.of (P p) _ (y i)) =
      into u q p d M l (TraceFrame.evaluate u q p x y) := by
  let _ := StalkRing.ring D p
  let _ := onThreads u q p d l M
  dsimp only
  rw [equiv,LinearEquiv.trans_apply,vector_of]
  exact CompletedAction.equiv_of u q c p d l M a b hf hM (TraceFrame.basis u q c p hf x h y)

theorem unit (i : I) :
    equiv u q c p d l a b hf hM x h (Pi.single i 1) =
      into u q p d M l (TraceFrame.columns u q p x i) := by
  let _ := StalkRing.ring D p
  have e : (fun j => AdicCompletion.of (P p) (stalk S p) ((Pi.single i 1 : I → stalk S p) j)) =
      (Pi.single i 1 : I → baseRing D p P) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [Pi.single_eq_same]
      rfl
    · simp [hji]
  rw [← e,constant,TraceFrame.evaluate_single,one_smul]

theorem unit_value (i : I) (n : ℕ) :
    ev u q p d M l n (equiv u q c p d l a b hf hM x h (Pi.single i 1)) =
      TraceInterpolation.jet u q p d P M n (x i) := by
  rw [unit]
  rfl
end Oka.Grauert.FormalFrame
