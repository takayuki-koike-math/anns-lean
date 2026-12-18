module

public import Oka.DepthEntries

/-! The linear system for a scalar multiple of the identity to factor through a free presentation. -/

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

def vector (T : J → I → R) : J × I → R := fun z => T z.1 z.2

def columns (T : J → I → R) : I × J → J × I → R :=
  fun p z => T z.1 p.1 * T p.2 z.2

theorem compose_entries (f : (J → R) →ₗ[R] (I → R)) (h : (I → R) →ₗ[R] (J → R)) :
    Fintype.linearCombination R (columns (entries f)) (vector (entries h)) =
      vector (entries ((f.comp h).comp f)) := by
  funext z
  rw [Fintype.linearCombination_apply,Fintype.sum_prod_type,Finset.sum_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,vector,columns,entries_comp,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

theorem matrix_iff (f : (J → R) →ₗ[R] (I → R)) (s : R) :
    (∃ h : (I → R) →ₗ[R] (J → R), (f.comp h).comp f = s • f) ↔
      s • vector (entries f) ∈ Submodule.span R (Set.range (columns (entries f))) := by
  rw [← Fintype.range_linearCombination]
  constructor
  · rintro ⟨h,e⟩
    refine ⟨vector (entries h),?_⟩
    rw [compose_entries,e]
    rfl
  · rintro ⟨x,e⟩
    let h := Fintype.linearCombination R (fun i j => x (i,j))
    have a : vector (entries h) = x := by
      unfold h
      rw [entries_linear]
      rfl
    rw [← a,compose_entries] at e
    exact ⟨h,entries_iff.mp (funext fun j => funext fun i => congrFun e (j,i))⟩
end Oka.Grauert.Depth
