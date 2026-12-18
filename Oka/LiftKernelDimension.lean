module

public import Oka.LiftKernelSyzygies

/-! A numerical test for lifting relations: exactness of a fixed row of syzygies after specialization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R k : Type} [CommRing R] [Field k] {I J K : Type}
variable {c : k →+* R} {ε : R →+* k}
variable {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}
variable {a : (I → k) →ₗ[k] (J → k)} {b : (J → k) →ₗ[k] (K → k)}

variable (h : ε.comp c = RingHom.id k)
variable (e : A.range = B.ker) (w : Evaluates ε A a) (u : Evaluates ε B b)
include h e w u

theorem residue_complex : a.range ≤ b.ker := by
  rintro _ ⟨v,rfl⟩
  exact w.complex h u (fun x => show B (A x) = 0 from
    LinearMap.mem_ker.mp (e ▸ (show A x ∈ A.range from ⟨x,rfl⟩))) v

theorem residue_exact : KernelLift (RingHom.ker ε) B ↔ a.range = b.ker := by
  constructor
  · intro l
    apply le_antisymm (residue_complex h e w u)
    intro x hx
    obtain ⟨y,hy,he⟩ := l (sendRow c x) ((u.ker _).mpr (by rw [evaluate_constant h]; exact hx))
    have h' : y ∈ A.range := e.symm ▸ (show y ∈ B.ker from hy)
    obtain ⟨v,rfl⟩ := h'
    have t := residue_eq.mp he
    rw [evaluate_constant h,← w] at t
    exact ⟨_,t.symm⟩
  · intro t x hx
    have j := (u.ker x).mp hx
    rw [← t] at j
    obtain ⟨v,hv⟩ := (w.range h x).mpr j
    refine ⟨A v,?_,hv⟩
    exact LinearMap.mem_ker.mp (e ▸ (show A v ∈ A.range from ⟨v,rfl⟩))

variable [Fintype J]

theorem relation_dimension :
    Module.finrank k a.range + Module.finrank k b.range ≤ Fintype.card J ∧
    (KernelLift (RingHom.ker ε) B ↔
      Module.finrank k a.range + Module.finrank k b.range = Fintype.card J) := by
  have r := b.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at r
  have s := residue_complex h e w u
  have t := Submodule.finrank_mono s
  refine ⟨by omega,?_⟩
  rw [residue_exact h e w u]
  exact ⟨fun eq => by rw [eq,add_comm,r],fun _ => Submodule.eq_of_le_of_finrank_eq s (by omega)⟩
end Oka.Grauert.Perfect
