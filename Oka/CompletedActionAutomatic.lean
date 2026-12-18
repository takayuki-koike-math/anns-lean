module

public import Oka.CompletedActionFormal

/-! Every base-linear map out of a coherent proper tower is automatically linear for the completed scalars. -/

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

variable {p} in
def Compatible (z : baseRing D p P) (w : baseRing D p Q) : Prop :=
  let _ := StalkRing.ring D p
  ∀ m n, ∃ a : stalk S p, Represents (P p) z a m ∧ Represents (Q p) w a n

omit [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem same (z : baseRing D p P) : Compatible (P := P) (Q := P) (D := D) (p := p) z z := by
  let _ := StalkRing.ring D p
  dsimp only [Compatible]
  intro m n
  obtain ⟨a,ha⟩ := represents (P p) z (max m n)
  exact ⟨a,ha.down (le_max_left _ _),ha.down (le_max_right _ _)⟩

variable {r : ℕ} (k : Local Q)
include c a b hf hM

theorem compatible_smul (j : TraceContinuity.Refines D p P Q)
    (v : threads u q p d M l →ₗ[stalk S p] threads u r p d N k)
    (z : baseRing D p P) (w : baseRing D p Q) (e : Compatible (p := p) z w)
    (x : threads u q p d M l) :
    let _ := onThreads u q p d l M
    let _ := onThreads u r p d k N
    v (z • x) = w • v x := by
  let _ := StalkRing.ring D p
  let _ := onThreads u q p d l M
  let _ := onThreads u r p d k N
  apply TraceTower.ext
  intro n
  obtain ⟨m,t⟩ := TraceContinuity.controls u c p d a b hf hM l k j n
  obtain ⟨r',h,g⟩ := e m n
  have i := (ev_repr u q p d l M z r' x m h).trans ((ev u q p d M l m).map_smul r' x).symm
  refine (t q r N v _ _ i).trans ?_
  rw [v.map_smul,(ev u r p d N k n).map_smul]
  exact (ev_repr u r p d k N w r' _ n g).symm

theorem automatic (v : threads u q p d M l →ₗ[stalk S p] threads u r p d N l)
    (z : baseRing D p P) (x : threads u q p d M l) :
    let _ := onThreads u q p d l M
    let _ := onThreads u r p d l N
    v (z • x) = z • v x :=
  compatible_smul u q c p d l M a b hf hM l (TraceContinuity.of_le p D le_rfl)
    v z z (same p z) x
end Oka.Grauert.CompletedAction
