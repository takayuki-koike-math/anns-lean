module

public import Oka.SharpStalk

/-! Passing between jets in the stalk of the structure module and jets in the local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening StalkModule JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤)

theorem unitEquiv_germ (hp : p ∈ U) (a : Coeff S U) :
    unitEquiv c p (StalkRing.germ S hp a) = ComplexStalk.germ c (SheafOfModules.unit S) hp a :=
  unitMap_germ c hp a

theorem unitEquiv_global (p : Y) (a : Coeff S ⊤) :
    unitEquiv c p (global S p a) = atPoint c (SheafOfModules.unit S) p a :=
  unitMap_germ c trivial a

theorem unitEquiv_power (n : ℕ) (x : stalk S p) :
    unitEquiv c p x ∈ power D c (SheafOfModules.unit S) p n ↔ x ∈ maximal D p ^ n := by
  let _ := StalkRing.ring D p
  let N := SheafOfModules.unit S
  let _ := structureAt c N p
  let e := unitEquiv c p
  constructor
  · intro h
    have k : e.symm (e x) ∈ maximal D p ^ n := by
      refine Submodule.smul_induction_on (p := fun y => e.symm y ∈ maximal D p ^ n) h ?_ ?_
      · intro a ha v _
        rw [map_smul]
        exact Ideal.mul_mem_right _ _ ha
      · intro y z hy hz
        rw [map_add]
        exact Ideal.add_mem _ hy hz
    simpa using k
  · intro h
    have k := Submodule.smul_mem_smul h
      (show e 1 ∈ (⊤ : Submodule (stalk S p) (ComplexStalk.G c N p)) from Submodule.mem_top)
    rw [← map_smul, smul_eq_mul,mul_one] at k
    exact k
end Oka.Grauert.Nullstellensatz
