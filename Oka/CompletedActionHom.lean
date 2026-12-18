module

public import Oka.CompletedActionAutomatic

/-! Restriction of scalars is fully faithful for maps out of a coherent proper tower. -/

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

variable {r : ℕ}

omit [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem tower :
    let _ := StalkRing.ring D p
    let _ := onThreads u q p d l M
    IsScalarTower (stalk S p) (baseRing D p P) ↥(threads u q p d M l) := by
  let _ := StalkRing.ring D p
  let _ := onThreads u q p d l M
  constructor
  intro a z x
  have e : a • z = AdicCompletion.of (P p) (stalk S p) a * z :=
    Algebra.smul_def a z
  rw [e,mul_smul]
  exact of_smul u q p d l M a _

def upgrade (v : threads u q p d M l →ₗ[stalk S p] threads u r p d N l) :
    let _ := onThreads u q p d l M
    let _ := onThreads u r p d l N
    threads u q p d M l →ₗ[baseRing D p P] threads u r p d N l :=
  let _ := onThreads u q p d l M
  let _ := onThreads u r p d l N
  { toFun := v
    map_add' := v.map_add
    map_smul' := automatic u q c p d l M a b hf hM v }

include c a b hf hM in
theorem fully_faithful (N : SheafOfModules.{0} R) (r : ℕ) :
    let _ := StalkRing.ring D p
    let _ := onThreads u q p d l M
    let _ := onThreads u r p d l N
    let _ := tower u q p d l M
    let _ := tower u r p d l N
    Function.Bijective fun v : threads u q p d M l →ₗ[baseRing D p P] threads u r p d N l =>
      v.restrictScalars (stalk S p) := by
  let _ := StalkRing.ring D p
  let _ := onThreads u q p d l M
  let _ := onThreads u r p d l N
  let _ := tower u q p d l M
  let _ := tower u r p d l N
  dsimp only
  constructor
  · intro v w e
    exact LinearMap.ext fun x => DFunLike.congr_fun e x
  · intro v
    exact ⟨upgrade u q c p d l M a b hf hM v,LinearMap.ext fun _ => rfl⟩
end Oka.Grauert.CompletedAction
