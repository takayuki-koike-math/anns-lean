module

public import ANNS.ChapterIII.ProjectiveDuality
public import ANNS.ChapterIII.PivotAxis
public import Mathlib.LinearAlgebra.Matrix.Dual

/-! # ANNS III.2.26. The coordinate duality sending a row to its hyperplane -/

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

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveMetric

open ProjectiveAtlas FubiniStudy HolBundle
open scoped ComplexConjugate ComplexOrder Matrix

namespace QuotientLine

open scoped Matrix
set_option maxRecDepth 4096

abbrev row (n : ℕ) := dotProductEquiv ℂ (Fin (n+1))

def covectors (n : ℕ) : Space n ≃ ℙ ℂ (Module.Dual ℂ (H (n+1))) where
  toFun := Projectivization.map (row n).toLinearMap (row n).injective
  invFun := Projectivization.map (row n).symm.toLinearMap (row n).symm.injective
  left_inv p := by
    induction p using Projectivization.ind with
    | h v hv => simp [Projectivization.map_mk]
  right_inv p := by
    induction p using Projectivization.ind with
    | h v hv => simp [Projectivization.map_mk]

def hyperplanes (n : ℕ) : Space n ≃ Hyperplane (H (n+1)) :=
  (covectors n).trans (duality _)

abbrev kernelSpace (p : Space n) := (hyperplanes n p).carrier

theorem kernel_mk {a : H (n+1)} (ha : a ≠ 0) :
    kernelSpace (Projectivization.mk ℂ a ha) = LinearMap.ker (row n a) :=
  duality_mk (row n a) (fun h ↦ ha ((row n).injective (h.trans (map_zero _).symm)))

theorem kernel_point (i : Fin (n+1)) (z : H n) {v : H (n+1)} :
    v ∈ kernelSpace (point (pivot i) z) ↔ normalizedVec i z ⬝ᵥ v = 0 := by
  rw [point,kernel_mk]
  rfl

end QuotientLine

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
