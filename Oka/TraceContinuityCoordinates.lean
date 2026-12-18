module

public import Oka.TraceContinuityExtend

/-! Maps from uncompleted classes into a bounded target extend uniquely to compatible classes. -/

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

variable {Z : Type} [AddCommGroup Z] [Module (StalkRing.stalk S p) Z]
variable (v : H u.σ p M q →ₗ[StalkRing.stalk S p] Z)
variable (k : ∃ n : ℕ, power D P n p ≤ Module.annihilator (StalkRing.stalk S p) Z)

def fromClasses (k : ∃ n : ℕ, power D P n p ≤ Module.annihilator (StalkRing.stalk S p) Z) :
    threads u q p d M l →ₗ[StalkRing.stalk S p] Z :=
  let _ := StalkRing.ring D p
  (extend (I := P p) v k).comp (TraceFormal.equiv u q c p d a b hf hM l).symm.toLinearMap

theorem fromClasses_into (x : H u.σ p M q) :
    fromClasses u q c p d a b hf hM l v k (into u q p d M l x) = v x := by
  rw [← TraceFormal.equiv_of u q c p d a b hf hM l]
  unfold fromClasses
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

include c a b hf hM k in
theorem bounded :
    ∃! w : threads u q p d M l →ₗ[StalkRing.stalk S p] Z, ∀ x, w (into u q p d M l x) = v x :=
  ⟨fromClasses u q c p d a b hf hM l v k,fromClasses_into u q c p d a b hf hM l v k,
    fun w e => determined u q c p d a b hf hM l _ k.choose_spec w _
      (fun x => (e x).trans (fromClasses_into u q c p d a b hf hM l v k x).symm)⟩
end Oka.Grauert.TraceContinuity
