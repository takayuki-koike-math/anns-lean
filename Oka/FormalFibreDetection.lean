module

public import Oka.ComplexNakayama
public import Oka.FormalFibreExtension
public import Oka.PrincipalWindows

/-! A finite-order comparison detects the support of the higher direct image even for modules with parameter torsion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable (M) (z : Coeff S ⊤) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open OnFibre
variable [T2Space X] [T1Space Y]
variable (a : Atlas A) (hp : ZeroOnlyAt D z p)


omit [T2Space X] [T1Space Y] in
theorem zero_of_off (h : p ∉ moduleSupport (Parameter.image u M q)) (n : ℕ) :
    adicMap u M z q c p n = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [adicMap_mk,germ_zero c h x,map_zero]
  rfl

omit [T2Space X] [T1Space Y] in
theorem detect (b : Atlas B) (hz : value D z p = 0)
    (ht : (Parameter.image u M q).IsFiniteType) {d : ℕ}
    (hd : Tower.ProKernel (adicMap u M z q c p) (reductions D c (Parameter.image u M q) p z) d)
    (he : adicMap u M z q c p (d+1) = 0) :
    p ∉ moduleSupport (Parameter.image u M q) := by
  apply (residue_zero_iff D c b ht hz).mp
  rw [← pow_one z]
  apply _root_.subsingleton_of_forall_eq 0
  intro x
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact hd 1 (Submodule.Quotient.mk x) (by rw [he]; rfl)

theorem detect_change (b : Atlas B) (hz : value D z p = 0)
    (ht : (Parameter.image u M q).IsFiniteType) {d : ℕ}
    (hd : Tower.ProKernel (adicMap u M z q c p) (reductions D c (Parameter.image u M q) p z) d) :
    change u M z q c p a hp (d+1) = 0 ↔ p ∉ moduleSupport (Parameter.image u M q) := by
  constructor
  · intro e
    apply detect u M z q c p b hz ht hd
    refine LinearMap.ext fun x => ?_
    apply (atLevel u M z q c p a hp (d+1)).injective
    rw [LinearMap.zero_apply,map_zero]
    exact LinearMap.congr_fun e x
  · intro h
    rw [change,zero_of_off u M z q c p h,LinearMap.comp_zero]

end Oka.Grauert.FormalFibre
