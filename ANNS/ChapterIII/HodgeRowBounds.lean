module

public import ANNS.ChapterIII.HodgeDiamondBoundary

/-! # ANNS III.2.128. A one-dimensional row forces a diagonal Hodge piece -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

open ANNS.AlgebraicTopology
open scoped ContinuousMap

variable [T2Space X] [CompactSpace X]
open Dolbeault

theorem piece_le (hg : g.Kahler) (p q : ℕ) : number A p q ≤ singularBetti X (p+q) := by
  rw [singular_hodge_sum g hg]
  convert Finset.single_le_sum (f := fun i ↦ number A i (p+q-i))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : p < p+q+1)) using 1
  rw [Nat.add_sub_cancel_left]

theorem pair_le (hg : g.Kahler) (hne : p ≠ q) : 2 * number A p q ≤ singularBetti X (p+q) := by
  have h : ({p,q} : Finset ℕ) ⊆ Finset.range (p+q+1) := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    exact Finset.mem_range.mpr (by omega)
  rw [singular_hodge_sum g hg]
  have h' := Finset.sum_le_sum_of_subset (f := fun i ↦ number A i (p+q-i)) h
  rw [Finset.sum_pair hne,Nat.add_sub_cancel_left,Nat.add_sub_cancel,number_symmetry g hg q p,
    ← two_mul] at h'
  exact h'

include g in
theorem row_boundary [PathConnectedSpace X] (hg : g.Kahler) (hk : n+n ≤ k) :
    singularBetti X k ≤ 1 := by
  rw [singular_hodge_sum g hg]
  by_cases he : n+n = k
  · subst k
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))]
    · rw [Nat.add_sub_cancel_left,number_top g hg]
    · exact fun i _ hi ↦ number_zero g (by omega)
  · rw [Finset.sum_eq_zero (fun i _ ↦ number_zero g (by omega))]
    exact Nat.zero_le _

theorem row_criterion [Nonempty X] (hg : g.Kahler) (h : ∀ k, singularBetti X k ≤ 1) (p q : ℕ) :
    number A p q = if p = q ∧ p ≤ n then 1 else 0 := by
  by_cases hn : p = q
  · subst q
    by_cases hp : p ≤ n
    · rw [ite_eq_left ⟨rfl,hp⟩]
      exact le_antisymm ((piece_le g hg p p).trans (h _)) (diagonal_pos g hg hp)
    · rw [ite_eq_right (by simp [hp])]
      exact number_zero g (by omega)
  · rw [ite_eq_right (by simp [hn])]
    have := (pair_le g hg hn).trans (h _)
    omega

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
