module

public import ANNS.ChapterIII.ProjectiveKahlerBetti

/-! # ANNS III.2.128. Hodge numbers, Betti numbers and nonzero powers on complex projective space -/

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

open ProjectiveTopology ProjectiveAtlas

theorem example_2_128 (n p q : ℕ) :
    number (standard n) p q = if p = q ∧ p ≤ n then 1 else 0 := by
  let := projective_path n
  exact row_criterion (fs n) (fs_kahler n) (projective_betti_le n) p q

theorem projective_betti (n k : ℕ) :
    singularBetti (CP n) k = if Even k ∧ k ≤ 2*n then 1 else 0 := by
  rw [singular_hodge_sum (fs n) (fs_kahler n)]
  split
  · rename_i h
    obtain ⟨⟨j,rfl⟩,hj⟩ := h
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
    · rw [example_2_128,ite_eq_left (by omega)]
    · intro i _ hi
      rw [example_2_128,ite_eq_right (by omega)]
  · rename_i h
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [example_2_128,ite_eq_right]
    rw [Finset.mem_range] at hi
    exact fun ⟨he,hl⟩ ↦ h ⟨⟨i,by omega⟩,by omega⟩

theorem projective_power {j n : ℕ} (hj : j ≤ n) :
    singularComparison (fs n) (j+j) (kahlerClass (fs n) (fs_kahler n) j) ≠ 0 := by
  let := projective_path n
  exact singular_power_ne_zero (fs n) (fs_kahler n) hj

theorem projective_plane :
    (∀ i : Fin 3, number (standard 2) i i = 1) ∧
    (∀ p q, p ≠ q → number (standard 2) p q = 0) := by
  constructor
  · intro i
    rw [example_2_128,ite_eq_left (by omega)]
  · intro p q hp
    rw [example_2_128,ite_eq_right (by omega)]

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
