module

public import ANNS.ChapterIII.CubicBijection

/-! # ANNS III.2.47. The two preimages of the node and the unique preimage at infinity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

open ANNS.Projective Atlas ProjectiveAtlas
open scoped LinearAlgebra.Projectivization

namespace NodalCubic

theorem cases_param (p : P 1) : p = infinity ∨ ∃ u, p = param u := by
  induction p using Projectivization.ind with
  | h v hv =>
    by_cases ht : v 1 = 0
    · left
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
        ⟨v 0,by funext i; fin_cases i <;> simp [ht]⟩
    right
    refine ⟨v 0 / v 1,(Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨v 1,?_⟩⟩
    funext i
    fin_cases i <;> simp
    field_simp

theorem param_inj : Function.Injective param := by
  intro u v e
  obtain ⟨a,h⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp e
  have ha : a = 1 := by simpa using congrFun h 1
  simpa [ha] using (congrFun h 0).symm

theorem far_ne : far ≠ node := by
  rw [node,plane_mk,far]
  intro e
  obtain ⟨a,h⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp e
  simpa using congrFun h 1

theorem param_node (u : ℂ) : nu (param u) = node ↔ u = 1 ∨ u = -1 := by
  rw [nu_param,node,plane_inj.eq_iff]
  constructor
  · intro h
    have hu : u ^ 2 = 1 := sub_eq_zero.mp (congrFun h 0)
    exact sq_eq_one_iff.mp hu
  rintro (rfl|rfl) <;> funext i <;> fin_cases i <;> norm_num

theorem node_iff (p : P 1) : nu p = node ↔ p = param 1 ∨ p = param (-1) := by
  constructor
  · intro h
    rcases cases_param p with rfl | ⟨u,rfl⟩
    · exact (far_ne (nu_infinity.symm.trans h)).elim
    exact ((param_node u).mp h).imp (congrArg param) (congrArg param)
  rintro (rfl|rfl)
  · exact (param_node _).mpr (.inl rfl)
  · exact (param_node _).mpr (.inr rfl)

theorem far_iff (p : P 1) : nu p = far ↔ p = infinity :=
  ⟨fun h ↦ (off_node (nu_infinity ▸ nu_mem infinity) far_ne).unique h nu_infinity,
    fun h ↦ h.symm ▸ nu_infinity⟩

theorem range_nu : Set.range nu = curve := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr nu_mem) fun p h ↦ ?_
  by_cases he : p = node
  · exact ⟨param 1,((node_iff _).mpr (.inl rfl)).trans he.symm⟩
  exact ⟨inverse p,nu_inverse h he⟩

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
