module

public import Oka.LocalBaseChange

/-! With a single regular local equation the comparison is always injective. For one equation the successive tests reduce to a single test on the higher image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SmoothCurve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {z w : Coeff S ⊤} {l m : List (Coeff S ⊤)}

theorem one_injective (h : Resolves u M c p [z]) :
    Function.Injective (Adic.compare u M q c p [z]) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [compare_mk,toCut_cons] at hx
  change pushMap u q c p (𝟙 (fibre u M z)) _ = 0 at hx
  rw [push_id] at hx
  obtain ⟨b,hb⟩ := (factor_kernel u M q c p ((resolves_cons u M c p).mp h).1 v).mp hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ((mem_cons D c p).mpr ⟨b,0,Submodule.zero_mem _,by rw [hb,add_zero]⟩)

theorem injective (h : Resolves u M c p l) (n : l.length = 1) :
    Function.Injective (Adic.compare u M q c p l) := by
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp n
  exact one_injective u M q c p h

theorem stage (n : l.length = 1) :
    Stagewise u M q c p l ↔ Weak D c p (Parameter.image u M q) l := by
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp n
  let _ := StalkRing.ring D p
  let _ := structureAt c (Parameter.image u M q) p
  refine ⟨fun k => ?_,fun e => ⟨weak_head c p e,trivial⟩⟩
  apply (isWeaklyRegular_singleton_iff (G c (Parameter.image u M q) p)
    (global S p z)).mpr
  intro x y e
  apply ((stagewise_cons u M q c p).mp k).1
  rw [← global_act,← global_act]
  exact e
end Oka.Grauert.SmoothCurve
