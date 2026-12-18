module

public import Oka.ClassChangeProject

/-! When the outgoing matrix splits, the kernel of specialization consists of multiples of the ideal. -/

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
theorem Presents.ker_le (m : Presents C j ⊥ A B) (a : Modulo P e) (h : TermFlat C)
    (u : Induces e D W f) (t : Split B) {x : T} (hx : f x = 0) :
    x ∈ P • (⊤ : Submodule R T) := by
  obtain ⟨F,G,rfl,rfl,s,r⟩ := m
  have := G.finite
  have l := a.step h s r
  have v := a.ready h r
  obtain ⟨y,hy,rfl⟩ := r.onto D x
  rw [u.value r v,v.null l] at hx
  obtain ⟨z,hz⟩ := hx
  obtain ⟨L,hL⟩ := r.value_map sc t
  have e' : L (F.out z) = 0 := by
    rw [hL _ (Inside.bottom.mpr (s.square z)),r.null s]
    exact ⟨z,Inside.bottom.mpr (sub_self _)⟩
  have f' : L (y - F.out z) ∈ P • (⊤ : Submodule R T) :=
    Inside.maps_into L hz
  rwa [map_sub,e',sub_zero,hL y hy] at f'
end Oka.Grauert.Perfect
