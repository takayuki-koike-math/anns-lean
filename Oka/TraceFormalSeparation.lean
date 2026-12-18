module

public import Oka.TraceFormalTheorem

/-! At points of the zero set all orders of restriction detect classes. No isolated-zero assumption. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceFormal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower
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
variable {P Q : Ideals S} (l : Local P)

include c a b hf hM

theorem separate (P : Ideals S) (hp : P p ≠ ⊤) :
    Function.Injective (TraceTower.of u q p M P) := by
  let _ := StalkModule.structureAt c (Parameter.image u M q) p
  let e := linear u q c p hf
  intro x y h
  obtain ⟨v,rfl⟩ := e.surjective x
  obtain ⟨z,rfl⟩ := e.surjective y
  refine congrArg e (LocalAdic.separated u M q c p a b hf hM hp ?_)
  exact (transport u q c p hf P).injective
    ((transport_of u q c p hf P v).trans (h.trans (transport_of u q c p hf P z).symm))

theorem injective (hp : P p ≠ ⊤) :
    Function.Injective (into u q p d M l) := by
  intro x y h
  apply separate u q c p a b hf hM P hp
  apply (equiv u q c p d a b hf hM l).injective
  rw [equiv_of,equiv_of,h]

include l in
theorem detects (hp : P p ≠ ⊤) (x y : H u.σ p M q) :
    x = y ↔ ∀ n, send u q p d P M n x = send u q p d P M n y := by
  refine ⟨by rintro rfl; exact fun _ => rfl,fun h => ?_⟩
  exact injective u q c p d a b hf hM l hp (TraceTower.ext u q p d M l h)
end Oka.Grauert.TraceFormal
