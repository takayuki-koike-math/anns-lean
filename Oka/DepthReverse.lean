module

public import Oka.DepthReflection

/-! A bound on the dimension of the splitting obstruction descends regular sequences through a right exact pair. -/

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

variable [IsNoetherianRing R] [IsLocalRing R]

theorem reflects_cut (m : RegularThrough R M (k+1))
    (u : ringKrullDim (R ⧸ splitIdeal f) < d)
    (h : ((d+k : ℕ) : ℕ∞) ≤ value R R)
    (a : IsWeaklyRegular R l) (b : l.length ≤ k) :
    Reflects f (Ideal.ofList l) := by
  obtain ⟨s,t,z⟩ := extend_inside u ((Nat.cast_le.mpr (Nat.add_le_add_left b d)).trans h) a
  exact reflects_of_regular t (regular_last (m _ (by simp [b]) z))

theorem descend_through (a : Function.Exact f g) (v : Function.Surjective g)
    (m : RegularThrough R M (k+1)) (t : RegularThrough R N k)
    (u : ringKrullDim (R ⧸ splitIdeal f) < d)
    (h : ((d+k : ℕ) : ℕ∞) ≤ value R R) :
    Function.Injective f ∧ RegularThrough R L k := by
  refine ⟨reflects_bot.mp (by rw [← Ideal.ofList_nil]; exact reflects_cut m u h (IsWeaklyRegular.nil R R) (Nat.zero_le _)),?_⟩
  intro r b w
  rw [isWeaklyRegular_iff_Fin]
  intro i
  have s := (isWeaklyRegular_iff_Fin _ _).mp (t r b w) i
  refine descend a v ?_ s
  rw [← Ideal.ofList_singleton,← Ideal.ofList_append]
  apply reflects_cut m u h
  · exact (isWeaklyRegular_append_iff R _ _).mpr
      ⟨((isWeaklyRegular_append_iff R _ (r.drop i.val)).mp (by
        rw [List.take_append_drop]; exact w)).1,
        (isWeaklyRegular_singleton_iff _ _).mpr ((isWeaklyRegular_iff_Fin _ _).mp w i)⟩
  · rw [List.length_append,List.length_take,List.length_singleton]
    exact (Nat.succ_le_succ (min_le_left _ _)).trans (i.isLt.trans_le b)
end Oka.Grauert.Depth
