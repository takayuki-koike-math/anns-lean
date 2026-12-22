module

public import ANNS.ChapterIII.UedaGaugeSeparation
public import ANNS.ChapterIII.UedaComponentCover

/-! # ANNS III.2.205–207. Integer powers of the unitary cocycle and its sheaf class -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}

theorem closed_power {a : Edges U G} (ha : Closed a) (n : ℤ) : Closed (n • a) := by
  unfold Cech.Closed
  rw [map_zsmul,ha,smul_zero]

theorem class_congr (hu : iSup U = ⊤) {a b : Edges U G} {ha : Closed a} {hb : Closed b}
    (e : a = b) : classOf hu a ha = classOf hu b hb := by subst b; rfl

theorem class_power (hu : iSup U = ⊤) {a : Edges U G} (ha : Closed a) (n : ℤ) :
    classOf hu (n • a) (closed_power ha n) = n • classOf hu a ha := by
  let p : ℤ →+ Class X G := {
    toFun k := classOf hu _ (closed_power ha k)
    map_zero' := (class_congr hu (zero_smul ℤ a)).trans (class_zero hu G)
    map_add' k l := (class_congr hu (add_smul k l a)).trans
      (add_class hu _ _ (closed_power ha k) (closed_power ha l)) }
  have e : p 1 = classOf hu a ha := class_congr hu (one_smul ℤ a)
  have h := map_zsmul p n (1:ℤ)
  rw [e,zsmul_eq_mul,mul_one] at h
  exact h

theorem point_power (t : Torus) (n : ℤ) :
    UedaEstimate.point (n • t) = UedaEstimate.point t ^ n := by
  change ((t.toMul ^ n : Circle) : ℂ) = _
  exact Circle.coe_zpow _ _

theorem value_power (a : Edges U G) (n : ℤ) (i j : I) (x : X) :
    Transition.value (n • a) i j x = n • Transition.value a i j x := by
  unfold Transition.value
  split
  · rfl
  exact (smul_zero n).symm

theorem transition_power (a : Edges U Torus) (n : ℤ) (i j : I) (x : X) :
    transition (n • a) i j x = transition a i j x ^ n := by
  rw [transition,value_power,point_power]
  rfl

theorem transition_mul (ha : Closed a) (i j k : I) (x : X)
    (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    transition a i j x * transition a j k x = transition a i k x := by
  unfold transition
  rw [← point_add,Transition.value_add a ha i j k x hi hj hk]

theorem transition_ne (a : Edges U Torus) (i j : I) (x : X) :
    transition a i j x ≠ 0 :=
  norm_ne_zero_iff.mp ((point_norm _).trans_ne one_ne_zero)

theorem transition_self (ha : Closed a) (i : I) {x : X} (hi : x ∈ U i) :
    transition a i i x = 1 :=
  mul_left_cancel₀ (transition_ne a i i x)
    ((transition_mul ha i i i x hi hi hi).trans (mul_one _).symm)

end ANNS.ChapterIII.FiberExpansion
