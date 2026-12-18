module

public import Oka.DepthExact
public import Oka.RegularFree

/-! A syzygy of order k preserves every weakly regular sequence on the ring of length at most k. -/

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

def RegularThrough (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (k : ℕ) : Prop :=
  ∀ l : List R, l.length ≤ k → IsWeaklyRegular R l → IsWeaklyRegular M l

theorem through_zero (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    RegularThrough R M 0 := by
  intro l t _
  rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero t)]
  exact IsWeaklyRegular.nil R M

theorem flat_through [Module.Flat R M] (k : ℕ) : RegularThrough R M k := by
  intro l _ t
  exact ((TensorProduct.rid R M).isWeaklyRegular_congr l).mp t.isWeaklyRegular_lTensor

variable {f : M →ₗ[R] N} {g : N →ₗ[R] L}

theorem regular_cut (u : Function.Injective f) (a : Function.Exact f g)
    (v : Function.Surjective g) (h : IsWeaklyRegular L l) :
    Function.Injective (Submodule.mapQ _ _ f
      (Submodule.smul_top_le_comap_smul_top (Ideal.ofList l) f)) := by
  have z : Function.Exact (0 : M →ₗ[R] M) f := by
    intro y
    simp only [Set.mem_range,LinearMap.zero_apply,exists_const]
    exact (map_eq_zero_iff f u).trans eq_comm
  have t := map_first_exact_on_four_term_right_exact_of_isSMulRegular_last z a v h
  rw [Submodule.mapQ_zero] at t
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨w,e⟩ := (t y).mp hy
  exact e.symm.trans (LinearMap.zero_apply w)

theorem through_step (u : Function.Injective f) (a : Function.Exact f g)
    (v : Function.Surjective g) (h : RegularThrough R N (k+1))
    (t : RegularThrough R L k) : RegularThrough R M (k+1) := by
  intro r z w
  rw [isWeaklyRegular_iff_Fin]
  intro i
  have b := (isWeaklyRegular_iff_Fin _ _).mp (h r z w) i
  have j : IsWeaklyRegular R (r.take i.val) :=
    ((isWeaklyRegular_append_iff _ _ (r.drop i.val)).mp (by
      rw [List.take_append_drop]; exact w)).1
  have e : (r.take i.val).length ≤ k := by
    rw [List.length_take]
    exact min_le_of_left_le (Nat.le_of_lt_succ (i.isLt.trans_le z))
  exact IsSMulRegular.of_injective _ (regular_cut u a v (t _ e j)) b

theorem through_free [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M]
    (h : RegularThrough R M k) (u : IsWeaklyRegular R l)
    (t : Ideal.ofList l = maximalIdeal R) (e : l.length ≤ k) : Module.Free R M :=
  RegularSequence.free_of_weak (h _ e u) t
end Oka.Grauert.Depth
