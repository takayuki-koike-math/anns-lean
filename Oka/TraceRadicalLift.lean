module

public import Oka.TraceRadicalEquivalence

/-! Change of the germ of the ideal commutes with every lifted linear map and in particular with coefficient morphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceRadical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower TraceContinuity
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
variable {Z : Ideals S} (k : Local Z) (j : Refines D p P Q)

theorem lift (v : H u.σ p M q →ₗ[StalkRing.stalk S p] H u.σ p N r) :
    (restrict u r c p d a b hn hN l t j).comp
        (TraceLong.lift u c p d a b hf hM l hn hN v) =
      (TraceLong.lift u c p d a b hf hM t hn hN v).comp
        (restrict u q c p d a b hf hM l t j) := by
  apply unique u q c p d a b hf hM l t j
  intro x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,TraceLong.lift_into,restrict_into,
    restrict_into,TraceLong.lift_into]

theorem natural (v : M ⟶ N) (x : threads u q p d M l) :
    restrict u q c p d a b hn hN l t j (TraceTower.map u q p d v l l le_rfl x) =
      TraceTower.map u q p d v t t le_rfl (restrict u q c p d a b hf hM l t j x) := by
  have e := lift u q c p d a b hf hM l hn hN t j (TraceTower.induced u.σ p q v)
  rw [TraceLong.lift_coefficient,TraceLong.lift_coefficient] at e
  exact DFunLike.congr_fun e x

theorem equiv_natural (e : ∀ᶠ y in 𝓝 p, y ∈ zeros P ↔ y ∈ zeros Q)
    (v : M ⟶ N) (x : threads u q p d M l) :
    equiv u q c p d a b hn hN l t e (TraceTower.map u q p d v l l le_rfl x) =
      TraceTower.map u q p d v t t le_rfl (equiv u q c p d a b hf hM l t e x) :=
  natural u q c p d a b hf hM l hn hN t ((both p D b l t).mpr e).1 v x
end Oka.Grauert.TraceRadical
