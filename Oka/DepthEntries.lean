module

public import Oka.DepthPresentation

/-! Entries of linear maps between finite free modules and the coefficients of their composites. -/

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
variable {p q : Ideal R} {n k d : ℕ} {x : R} {l : List R}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

omit [Fintype I] in
def entries (f : (J → R) →ₗ[R] (I → R)) : J → I → R :=
  fun j => f (Pi.basisFun R J j)

omit [Fintype I] in
theorem entries_iff {f g : (J → R) →ₗ[R] (I → R)} : entries f = entries g ↔ f = g :=
  ⟨fun e => (Pi.basisFun R J).ext (fun j => congrFun e j),fun e => congrArg entries e⟩

omit [Fintype I] in
theorem entries_linear (T : J → I → R) : entries (Fintype.linearCombination R T) = T := by
  funext j
  rw [entries,Pi.basisFun_apply,Fintype.linearCombination_apply,Finset.sum_eq_single j]
  · simp
  · intro i _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

omit [Fintype I] in
theorem entries_apply (f : (J → R) →ₗ[R] (I → R)) (x : J → R) (i : I) :
    f x i = ∑ j, x j * entries f j i := by
  have h := entries_iff.mp (entries_linear (entries f))
  exact (congrFun (LinearMap.congr_fun h.symm x) i).trans (by
    simp only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul])

omit [Fintype I] in
theorem entries_comp (g : (K → R) →ₗ[R] (I → R)) (f : (J → R) →ₗ[R] (K → R))
    (j : J) (i : I) : entries (g.comp f) j i = ∑ k, entries f j k * entries g k i :=
  entries_apply g (entries f j) i
end Oka.Grauert.Depth
