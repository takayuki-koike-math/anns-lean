module

public import Oka.ResidueGenerators

/-! Lifting a complex relation to a genuine relation over the analytic stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)


theorem lift_multiple (v : I → G c M p) (hv : generates c M p v) (x : G c M p)
    (h : project D c M p x = 0) :
    let _ := StalkRing.ring D p
    let _ := structureAt c M p
    ∃ w : I → stalk S p, Fintype.linearCombination (stalk S p) v w = x ∧
      ∀ i, StalkRing.eval D p (w i) = 0 := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  have hs : Function.Surjective (Fintype.linearCombination (stalk S p) v) := by
    rw [← LinearMap.range_eq_top,Fintype.range_linearCombination]
    exact hv
  dsimp only
  refine Submodule.smul_induction_on ((project_zero D c M p x).mp h) ?_ ?_
  · intro a ha y _
    obtain ⟨w,rfl⟩ := hs y
    refine ⟨a • w,map_smul _ _ _,?_⟩
    intro i
    rw [Pi.smul_apply,smul_eq_mul,map_mul,(mem_maximal D _).mp ha,zero_mul]
  · rintro x y ⟨v,hv,he⟩ ⟨w,hw,hf⟩
    exact ⟨v+w,by rw [map_add,hv,hw],fun i => by rw [Pi.add_apply,map_add,he,hf,add_zero]⟩

include hc

theorem lift_relation (v : I → G c M p) (hv : generates c M p v) (a : I → ℂ)
    (ha : columns D c M p v a = 0) :
    let _ := StalkRing.ring D p
    let _ := structureAt c M p
    ∃ w : I → stalk S p, Fintype.linearCombination (stalk S p) v w = 0 ∧
      ∀ i, StalkRing.eval D p (w i) = a i := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  let z := fun i => StalkModule.constants c p (a i)
  have e : StalkRing.eval D p ∘ z = a := funext fun i => evaluate D c p b hc (a i)
  have he := project_combination D c M p b hc v z
  dsimp only at he
  rw [e] at he
  obtain ⟨w,hw,he⟩ := lift_multiple D c M p v hv _ (he.trans ha)
  exact ⟨z-w,by rw [map_sub,hw,sub_self],fun i => by
    rw [Pi.sub_apply,map_sub,he,sub_zero]; exact congrFun e i⟩

end Oka.Grauert.LocalRank
