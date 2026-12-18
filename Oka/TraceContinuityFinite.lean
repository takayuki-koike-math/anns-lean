module

public import Oka.TraceContinuityUniversal

/-! Automatic continuity: one finite source level determines each target level of every stalk-linear map. -/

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

include c a b hf hM
variable {Z : Type} [AddCommGroup Z] [Module (StalkRing.stalk S p) Z]

theorem kernel_le (m j : ℕ) (r : m ≤ j) (e : LinearMap.ker (send u q p d P M j) ≤ multiples u q p M P m)
    (h : power D P m p ≤ Module.annihilator (StalkRing.stalk S p) Z)
    (v : threads u q p d M l →ₗ[StalkRing.stalk S p] Z) :
    LinearMap.ker (ev u q p d M l j) ≤ LinearMap.ker v := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.noetherian D b p
  let g := TraceFormal.equiv u q c p d a b hf hM l
  intro x hx
  obtain ⟨z,rfl⟩ := g.surjective x
  have d₀ := depends (n := m) (P p).fg_of_isNoetherianRing h (v.comp g.toLinearMap)
  apply d₀
  obtain ⟨y,hy⟩ := Submodule.Quotient.mk_surjective _ (jet u q p M P j z)
  have a : ev u q p d M l j (g z) = send u q p d P M j y :=
    (congrArg (TraceTower.compare u q p d M l j) hy).symm
  have b : y ∈ multiples u q p M P m := e (LinearMap.mem_ker.mpr
    (a.symm.trans (LinearMap.mem_ker.mp hx)))
  apply LinearMap.mem_ker.mpr
  exact (z.property r).symm.trans
      ((congrArg (AdicCompletion.transitionMap (P p) (H u.σ p M q) r) hy.symm).trans
        ((Submodule.Quotient.mk_eq_zero _).mpr b))
end Oka.Grauert.TraceContinuity
