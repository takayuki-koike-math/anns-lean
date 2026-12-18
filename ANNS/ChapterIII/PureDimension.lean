module

public import ANNS.ChapterIII.HolomorphicDimension
public import ANNS.ChapterIII.DimensionReduction

/-! # ANNS III.2.41. Pure dimension, manifold dimensions and constancy on connected components -/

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

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Dimension

open Branches
open scoped ENat

def Pure (R : LocRingSpC) (n : ℕ) : Prop :=
  Nonempty R.space ∧ ∀ x, localDim R x = n

theorem Pure.dim_eq (h : Pure R n) : dim R = n := by
  obtain ⟨p⟩ := h.1
  exact le_antisymm (iSup_le fun q ↦ (h.2 q).le) ((h.2 p).ge.trans (local_le R p))

theorem Pure.unique (h : Pure R m) (k : Pure R n) : m = n := by
  exact_mod_cast h.dim_eq.symm.trans k.dim_eq

theorem local_modeled (h : Modeled R) (x : R.space) :
    localDim R x = h.dimension x := smooth (h.at_dimension x)

theorem smooth_iff (h : Modeled R) (x : R.space) :
    localDim R x = n ↔ ModeledAt R x n := by
  rw [local_modeled h,← h.dimension_iff]
  exact_mod_cast Iff.rfl

theorem remark_2_41 (h : IsComplexManifold R) :
    Pure R n ↔ Nonempty R.space ∧ PureDim R n :=
  and_congr_right' (forall_congr' fun x ↦ smooth_iff h.chart x)

theorem manifold_component (h : IsComplexManifold R) {x y : R.space}
    (hy : y ∈ connectedComponent x) : localDim R x = localDim R y := by
  rw [local_modeled h.chart,local_modeled h.chart,h.chart.dimension_component hy]

theorem manifold_connected (h : IsComplexManifold R) [ConnectedSpace R.space] (x : R.space) :
    Pure R (h.chart.dimension x) := by
  refine ⟨⟨x⟩,?_⟩
  intro y
  rw [local_modeled h.chart,h.chart.dimension_locallyConstant.apply_eq_of_preconnectedSpace y x]

theorem reduction_pure (R : LocRingSpC) (n : ℕ) : Pure (Reduction.object R) n ↔ Pure R n := by
  constructor
  · intro h
    refine ⟨h.1.map (Reduction.topology R),?_⟩
    intro p
    obtain ⟨q,rfl⟩ := (Reduction.topology R).surjective p
    exact (reduction_local q).symm.trans (h.2 q)
  intro h
  exact ⟨h.1.map (Reduction.topology R).symm,fun q ↦ (reduction_local q).trans (h.2 _)⟩

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
