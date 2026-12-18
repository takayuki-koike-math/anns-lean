module

public import Oka.TraceFormalSeparation

/-! Every finite part of a compatible family is induced by one cohomology class, with an explicit compatible Cauchy choice of representatives. -/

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

theorem representatives (x : threads u q p d M l) :
    ∃ v : ℕ → H u.σ p M q,
      (∀ n, send u q p d P M n (v n) = ev u q p d M l n x) ∧
      ∀ n m, n ≤ m → v m - v n ∈ multiples u q p M P n := by
  let _ := StalkRing.ring D p
  obtain ⟨y,rfl⟩ := (formal_functions u q c p d a b hf hM l).surjective x
  choose v hv using fun n => Submodule.Quotient.mk_surjective _ (jet u q p M P n y)
  refine ⟨v,?_,?_⟩
  · intro n
    rw [evaluate,← hv,compare_mk]
  · intro n m e
    apply (Submodule.Quotient.mk_eq_zero _).mp
    rw [Submodule.Quotient.mk_sub,hv,sub_eq_zero]
    exact (congrArg (AdicCompletion.transitionMap (P p) (H u.σ p M q) e) (hv m)).trans
      (y.property e)

theorem approximate (x : threads u q p d M l) (m : ℕ) :
    ∃ v : H u.σ p M q, ∀ n ≤ m, send u q p d P M n v = ev u q p d M l n x := by
  obtain ⟨v,h,_⟩ := representatives u q c p d a b hf hM l x
  refine ⟨v m,fun n e => ?_⟩
  rw [← send_down u q p d l e,h,TraceTower.compatible]

theorem range_ev (n : ℕ) :
    LinearMap.range (ev u q p d M l n) = LinearMap.range (send u q p d P M n) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨v,h⟩ := approximate u q c p d a b hf hM l x n
    exact ⟨v,h n le_rfl⟩
  · rintro _ ⟨v,rfl⟩
    exact ⟨into u q p d M l v,rfl⟩
end Oka.Grauert.TraceFormal
