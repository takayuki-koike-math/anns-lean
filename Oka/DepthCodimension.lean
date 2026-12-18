module

public import Oka.DepthStep

/-! The codimension bound for every syzygy of a relatively flat module, allowing singular base rings. -/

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

theorem ClosedFibre.bound (c : ClosedFibre A R B n)
    (h : k ≤ n) (t : Relative A R B L k) :
    obstruction R B L < ((n-k : ℕ) : WithBot ℕ∞) := by
  generalize e : n-k = d
  induction d generalizing k L with
  | zero =>
    have o : k = n := by omega
    subst k
    let _ := c.last.mp t
    rw [free_obstruction,← WithBot.coe_natCast]
    exact WithBot.bot_lt_coe _
  | succ d ih =>
    obtain ⟨m,g,v⟩ := free_cover R L
    have a := LinearMap.exact_subtype_ker_map g
    obtain ⟨y,i⟩ := c.up g.ker.subtype_injective a v t
    have z := ih (k := k+1) (by omega) y (by omega)
    rw [← e]
    apply necessary c.onto g.ker.subtype_injective a v i t.2
      c.parameters.dimension.le c.parameters.depth
    exact z.trans (Nat.cast_lt.mpr (by omega))

theorem ClosedFibre.step [Module.Free R N] (c : ClosedFibre A R B n)
    (u : Function.Injective f) (a : Function.Exact f g) (v : Function.Surjective g)
    (h : k ≤ n) :
    Relative A R B L k ↔ Relative A R B M (k+1) ∧
      obstruction R B L < ((n-k : ℕ) : WithBot ℕ∞) :=
  ⟨fun t => ⟨(c.up u a v t).1,c.bound h t⟩,fun t => c.down u a v h t.1 t.2⟩

theorem ClosedFibre.flat_iff [Module.Free R N] (c : ClosedFibre A R B n)
    (u : Function.Injective f) (a : Function.Exact f g) (v : Function.Surjective g) :
    Over A R L ↔ Relative A R B M 1 ∧ obstruction R B L < n := by
  rw [← relative_zero (B := B),c.step u a v (Nat.zero_le n),Nat.sub_zero]
end Oka.Grauert.Depth
