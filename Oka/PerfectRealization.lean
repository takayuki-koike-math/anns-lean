module

public import Oka.PerfectRepresentatives

/-! The free complex after evaluation has exactly the prescribed cohomology: surjectivity on classes and equality of the two boundary spaces. -/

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
variable {C : Cochains R} {j : ℕ} {T : Type} [AddCommGroup T] [Module k T]
variable {F : Block C j I J} {G : Block C (j+1) J K}
variable (h : ε.comp c = RingHom.id k) (r : Ready (RingHom.ker ε) C (j+1) G)
variable (u : Evaluates ε G.out b) (D : Classes C j c T)

theorem realize_onto : Function.Surjective (realize h r u D) := by
  intro t
  obtain ⟨x,rfl⟩ := D.onto t
  obtain ⟨a,y,e,ha⟩ := r.represent x.val x.property
  let z : b.ker := ⟨sendRow ε a,(u.ker _).mp ha⟩
  refine ⟨z,?_⟩
  rw [realize_apply,eq_comm,← sub_eq_zero,← map_sub,D.exact]
  refine ⟨y,?_⟩
  change C.d j y = x.val - G.lift (sendRow c (sendRow ε a))
  rw [r.kills.constant h,e,add_sub_cancel_right]
  rfl

variable (s : Step (RingHom.ker ε) F G) (w : Evaluates ε F.out a)
include s w

theorem realize_zero (x : b.ker) :
    realize h r u D x = 0 ↔ x.val ∈ LinearMap.range a := by
  have m := (u.ker (sendRow c x.val)).mpr
    (by rw [evaluate_constant h]; exact x.property)
  rw [realize_apply,D.exact]
  change (∃ y, C.d j y = G.lift (sendRow c x.val)) ↔ _
  rw [s.boundary r.kills m,w.range h,evaluate_constant h]

theorem realize_kernel :
    Submodule.map b.ker.subtype (realize h r u D).ker = LinearMap.range a := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (realize_zero h r u D s w y).mp hy
  · intro hx
    have m : x ∈ b.ker := by
      obtain ⟨z,rfl⟩ := hx
      exact w.complex h u s.square z
    exact ⟨⟨x,m⟩,(realize_zero h r u D s w ⟨x,m⟩).mpr hx,rfl⟩
end Oka.Grauert.Perfect
