module

public import ANNS.ChapterIII.MetricCharts
public import ANNS.ChapterIII.Realize11

/-! # ANNS III.2, (140). Smooth (1,1)-forms in the exterior algebra -/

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

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace Fundamental

/-- Scalar tests avoid selecting a norm on a finite dimensional exterior algebra. -/
def SmoothExterior (w : H n → Alg n) (z : H n) : Prop :=
  ∀ l : Alg n →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun y ↦ l (w y)) z

def read (w : Alg n) : Mat n :=
  Matrix.of fun i j ↦ (exteriorBasis n).repr w (code (singleIndex n i) (singleIndex n j)) * (-I)

theorem read_pp (M : Mat n) : read (ppForm singleRow M) = M := by
  ext i j
  rw [read,Matrix.of_apply,repr_single,mul_assoc,mul_neg,I_mul_I,neg_neg,mul_one]

theorem read_smooth {w : H n → Alg n} {z : H n} (hw : SmoothExterior w z) :
    Smooth (read ∘ w) z := by
  intro i j
  let l : Alg n →ₗ[ℂ] ℂ :=
    (Finsupp.lapply (code (singleIndex n i) (singleIndex n j))).comp
      (exteriorBasis n).repr.toLinearMap
  exact (hw l).mul (contDiffAt_const (c := -I))

theorem smooth_iff {M : H n → Mat n} {z : H n} :
    SmoothExterior (fun y ↦ ppForm singleRow (M y)) z ↔ Smooth M z := by
  constructor
  · intro h
    simpa only [Function.comp_def,read_pp] using read_smooth h
  intro h l
  simp only [ppForm,map_sum,map_smul,smul_eq_mul]
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact (h i j).mul contDiffAt_const

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
