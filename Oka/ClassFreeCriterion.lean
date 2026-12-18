module

public import Oka.ClassFreeRetract
public import Oka.ClassFreeProjection

/-! Local freeness of cohomology is the relation lifting test for the incoming matrix. -/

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
theorem Presents.projective_iff (m : Presents C j ⊥ A B) (t : Split B) :
    Module.Projective R T ↔ Split A := by
  obtain ⟨r⟩ := m.model sc t
  obtain ⟨_,G,_,_,_,_⟩ := m
  have := G.finite
  exact r.projective_iff

include sc in
theorem Presents.free_iff [IsLocalRing R] (m : Presents C j ⊥ A B) (t : Split B) :
    Module.Free R T ↔ KernelLift (IsLocalRing.maximalIdeal R) A := by
  obtain ⟨r⟩ := m.model sc t
  obtain ⟨F,G,_,_,_,_⟩ := m
  have := F.finite
  have := G.finite
  rw [← split_iff_lift,← r.projective_iff]
  refine ⟨fun _ => inferInstance,fun e => ?_⟩
  have := Module.Finite.of_surjective r.classOf r.onto
  exact Module.free_of_flat_of_isLocalRing
end Oka.Grauert.Perfect
