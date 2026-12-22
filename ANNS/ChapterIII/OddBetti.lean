module

public import ANNS.ChapterIII.HodgeNumbers

/-! # ANNS III.2.126. The two halves of an odd row of the Hodge diamond -/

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

variable [T2Space X] [CompactSpace X]

theorem odd_row (hg : g.Kahler) (k : ℕ) : betti A (2*k+1) =
    2 * ∑ i ∈ Finset.range (k+1), number A i (2*k+1-i) := by
  let f := fun i ↦ number A i (2*k+1-i)
  rw [hodge_sum g hg]
  change ∑ i ∈ Finset.range (2*k+1+1), f i = 2 * ∑ i ∈ Finset.range (k+1), f i
  rw [show 2*k+1+1 = k+1+(k+1) by omega,Finset.sum_range_add,two_mul]
  congr 1
  rw [← Finset.sum_range_reflect f (k+1)]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  unfold f
  rw [number_symmetry g hg (k+1+i),show 2*k+1-(k+1+i) = k+1-1-i by omega,
    show 2*k+1-(k+1-1-i) = k+1+i by omega]

theorem odd_even (hg : g.Kahler) {k : ℕ} (hk : Odd k) : Even (betti A k) := by
  obtain ⟨j,rfl⟩ := hk
  rw [odd_row g hg,two_mul]
  exact ⟨_,rfl⟩

theorem first_betti (hg : g.Kahler) : betti A 1 = 2 * number A 0 1 := by
  simpa only [Nat.mul_zero,Nat.zero_add,Finset.sum_range_one,Nat.sub_zero] using odd_row g hg 0

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
