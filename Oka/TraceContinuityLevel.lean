module

public import Oka.TraceContinuityAlgebra

/-! Annihilators and finite generation of the individual terms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceContinuity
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
variable (hn : ProperSupport f N) (hN : Coherent R N)
variable {F : SheafOfModules.{0} R} (hk : ProperSupport f F) (hF : Coherent R F)
variable {r s : ℕ}
variable (t : Local Q)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
include l in
theorem annihilator (M : SheafOfModules.{0} R) (n : ℕ) :
    let _ := StalkRing.ring D p
    (P p)^n ≤ Module.annihilator (StalkRing.stalk S p) (level u q p d P M n) :=
  TraceIdeal.annihilated u q p d M (l.pow D n)

include c a b hf hM l in
theorem finite (n : ℕ) : Module.Finite (StalkRing.stalk S p) (level u q p d P M n) :=
  TraceLong.finite u q c p a b (TraceChart.proper u d hf P n)
    (((l.pow D n).pulled u).coherent T d hM)

include c a b hf hM
variable {L : Type} [AddCommGroup L] [Module (StalkRing.stalk S p) L]

theorem determined (n : ℕ) (h : power D P n p ≤ Module.annihilator (StalkRing.stalk S p) L)
    (v w : threads u q p d M l →ₗ[StalkRing.stalk S p] L)
    (e : ∀ x, v (into u q p d M l x) = w (into u q p d M l x)) :
    v = w := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.noetherian D b p
  let g := TraceFormal.equiv u q c p d a b hf hM l
  have r : v.comp g.toLinearMap = w.comp g.toLinearMap := by
    apply ext (V := H u.σ p M q) (n := n) (P p).fg_of_isNoetherianRing h
    intro x
    change v (TraceTower.comparison u q p d M l (TraceTower.of u q p M P x)) =
      w (TraceTower.comparison u q p d M l (TraceTower.of u q p M P x))
    rw [comparison_of,e]
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := g.surjective y
  exact DFunLike.congr_fun r x
end Oka.Grauert.TraceContinuity
