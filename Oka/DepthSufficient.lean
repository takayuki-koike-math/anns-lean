module

public import Oka.DepthNecessary

/-! A fibre codimension bound suffices to preserve exactness and to descend regular sequences. -/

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

theorem sufficient [IsNoetherianRing B] [IsLocalRing B] [Module.Free R N]
    (u : Function.Injective f) (a : Function.Exact f g) (v : Function.Surjective g)
    (s : (n : ℕ∞) ≤ value B B) (h : k ≤ n)
    (m : RegularThrough B (B ⊗[R] M) (k+1))
    (t : obstruction R B L < ((n-k : ℕ) : WithBot ℕ∞)) :
    Function.Injective (f.baseChange B) ∧ RegularThrough B (B ⊗[R] L) k := by
  have y := (obstruction_le B u a v).trans_lt t
  apply descend_through (right_exact B a v) (LinearMap.baseChange_surjective B v)
    m (flat_through _) y
  rwa [Nat.sub_add_cancel h]

theorem free_obstruction (B : Type) [CommRing B] [Algebra R B] [Module.Projective R M] :
    obstruction R B M = ⊥ := by
  rw [obstruction,projective_top,Ideal.map_top]
  exact ringKrullDim_eq_bot_of_subsingleton

theorem reflects_back (b : Function.Surjective (algebraMap R B))
    (a : Reflects (f.baseChange B) J) : Reflects f (J.comap (algebraMap R B)) := by
  intro w h
  rw [← tensor_mem_iff b] at h ⊢
  apply a
  rwa [LinearMap.baseChange_tmul]

theorem reflects_all (t : splitIdeal f = ⊤) (I : Ideal R) : Reflects f I := by
  apply reflects_of_regular ((Ideal.eq_top_iff_one _).mp t)
  intro x y h
  simpa using h
end Oka.Grauert.Depth
