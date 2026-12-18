module

public import Oka.ClassFreeModel

/-! Construct a cycle model for cohomology as soon as the outgoing matrix splits. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {F : Block C j I J} {G : Block C (j+1) J K} {H : Block C (j+2) K L}
variable {k T U : Type} [Field k] [AddCommGroup T] [Module k T] [AddCommGroup U] [Module k U]
variable {c : k →+* R} {D : Classes C j c T} {W : Classes E j c U}
variable {e : Arrow C E} {f : T →ₗ[k] U}
variable {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}
variable [Module R T]
variable (sc : ∀ z : R, ∀ x, D.cl (z • x) = z • D.cl x)

include sc in
theorem Presents.model (m : Presents C j ⊥ A B) (t : Split B) :
    Nonempty (CycleModel A T) := by
  obtain ⟨F,G,rfl,rfl,s,r⟩ := m
  obtain ⟨L,hL⟩ := r.value_map sc t
  obtain ⟨g,hg⟩ := t
  let p : (J → R) →ₗ[R] (J → R) := LinearMap.id - g.comp G.out
  have hp (x) : Inside ⊥ (G.out (p x)) := by
    apply Inside.bottom.mpr
    change G.out (x - g (G.out x)) = 0
    rw [map_sub,hg,sub_self]
  have k (x) (hx : Inside ⊥ (G.out x)) : p x = x := by
    change x - g (G.out x) = x
    rw [Inside.bottom.mp hx,map_zero,sub_zero]
  refine ⟨p,L.comp p,?_,fun x => k _ (Inside.bottom.mpr (s.square x)),
    fun x => congrArg L (k (p x) (hp x)),?_⟩
  · intro z
    obtain ⟨a,ha,rfl⟩ := r.onto D z
    exact ⟨a,(congrArg L (k a ha)).trans (hL a ha)⟩
  · intro x
    rw [LinearMap.comp_apply,hL _ (hp _),r.null s]
    exact exists_congr fun y => Inside.bottom.trans (sub_eq_zero.trans eq_comm)
end Oka.Grauert.Perfect
