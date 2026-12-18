module

public import Oka.DepthFibre

/-! One step up and down a finite free resolution with regular closed fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Depth
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 198000
open RingTheory Sequence IsLocalRing
open scoped ENat
variable {R : Type} [CommRing R]
variable {M N V L : Type} [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable [AddCommGroup V] [Module R V]
variable [AddCommGroup L] [Module R L]
variable {p q I : Ideal R} {n k d : ℕ} {x : R} {l : List R}
variable {f : M →ₗ[R] N} {g : N →ₗ[R] L}
variable {B : Type} [CommRing B] [Algebra R B] {J : Ideal B}
open scoped TensorProduct
variable {A : Type} [CommRing A] [Algebra A R]
variable [IsLocalRing A] [IsLocalRing R] [IsLocalRing B]
variable [IsNoetherianRing A] [IsNoetherianRing R] [IsNoetherianRing B]
variable [IsLocalHom (algebraMap A R)] [Module.Flat A R]

variable [Module.Finite R L]

omit [IsNoetherianRing B] in
theorem ClosedFibre.up [Module.Flat R N] (c : ClosedFibre A R B n)
    (u : Function.Injective f) (a : Function.Exact f g) (v : Function.Surjective g)
    (t : Relative A R B L k) :
    Relative A R B M (k+1) ∧ Function.Injective (f.baseChange B) := by
  have b : Over A R N := over_flat A
  have i := (over_iff c.onto c.ker u a v b).mp t.1
  exact ⟨⟨over_kernel u a v b t.1,through_step i (right_exact B a v)
    (LinearMap.baseChange_surjective B v) (flat_through _) t.2⟩,i⟩

theorem ClosedFibre.down [Module.Free R N] (c : ClosedFibre A R B n)
    (u : Function.Injective f) (a : Function.Exact f g) (v : Function.Surjective g)
    (h : k ≤ n) (m : Relative A R B M (k+1))
    (t : obstruction R B L < ((n-k : ℕ) : WithBot ℕ∞)) :
    Relative A R B L k := by
  obtain ⟨i,r⟩ := sufficient u a v c.parameters.depth h m.2 t
  exact ⟨(over_iff c.onto c.ker u a v (over_flat A)).mpr i,r⟩

theorem ClosedFibre.last (c : ClosedFibre A R B n) :
    Relative A R B L n ↔ Module.Free R L := by
  refine ⟨fun t => ?_,fun _ => relative_flat⟩
  obtain ⟨m,g,v⟩ := free_cover R L
  have a := LinearMap.exact_subtype_ker_map g
  have i := (c.up g.ker.subtype_injective a v t).2
  obtain ⟨r,o,w,z⟩ := c.parameters
  exact terminal c.onto a v i t.2 w z o.le
end Oka.Grauert.Depth
