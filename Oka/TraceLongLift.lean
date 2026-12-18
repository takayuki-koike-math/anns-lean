module

public import Oka.TraceLongModule

/-! Pass a linear map of fibre cohomology to the inverse limits of infinitesimal restrictions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceLong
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

variable {q}
variable (v : H u.σ p M q →ₗ[StalkRing.stalk S p] H u.σ p N r)

def lift : threads u q p d M l →ₗ[StalkRing.stalk S p] threads u r p d N l :=
  (TraceFormal.equiv u r c p d a b hn hN l).toLinearMap.comp
    ((complete u p P v).comp (TraceFormal.equiv u q c p d a b hf hM l).symm.toLinearMap)

theorem lift_equiv (x : completion u q p M P) :
    lift u c p d a b hf hM l hn hN v (TraceFormal.equiv u q c p d a b hf hM l x) =
      TraceFormal.equiv u r c p d a b hn hN l (complete u p P v x) := by
  unfold lift
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

theorem lift_into (x : H u.σ p M q) :
    lift u c p d a b hf hM l hn hN v (into u q p d M l x) =
      into u r p d N l (v x) := by
  rw [← TraceFormal.equiv_of u q c p d a b hf hM l,lift_equiv,complete_of,TraceFormal.equiv_of]

theorem lift_coefficient (v : M ⟶ N) (q : ℕ) :
    lift u c p d a b hf hM l hn hN (TraceTower.induced u.σ p q v) =
      TraceTower.map u q p d v l l le_rfl := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (TraceFormal.equiv u q c p d a b hf hM l).surjective x
  rw [lift_equiv,TraceFormal.natural u q c p d a b hf hM l hn hN v l le_rfl]
  exact congrArg (TraceFormal.equiv u q c p d a b hn hN l)
    (completed_self u q p v P y).symm
end Oka.Grauert.TraceLong
