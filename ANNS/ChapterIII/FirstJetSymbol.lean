module

public import ANNS.ChapterIII.SmoothStarSymbol

/-! # ANNS III.2.106. Vanishing first derivatives of geometric symbols in normal coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open TopologicalSpace Filter Set
open WithFrame.Connection

variable {U V : Opens (H n)} {x : H n} {a : H n → Mat n}
    {P Q : Mat n → Module.End ℂ (Alg n)}

theorem entries_jet (ha : NormalCoordinates.NormalAtZero a) :
    HasFDerivAt (fun y ↦ entries (a y)) (0 : H n →L[ℝ] Entries n) 0 := by
  apply hasFDerivAt_pi'.mpr
  intro i
  apply hasFDerivAt_pi'.mpr
  intro j
  simpa only [ContinuousLinearMap.comp_zero,entries] using (ha i j).jet.2

theorem SmoothSymbol.jet (hp : SmoothSymbol P) (ha : NormalCoordinates.NormalAtZero a)
    (v : Alg n) (d : Alg n →ₗ[ℂ] ℂ) :
    HasFDerivAt (fun y ↦ d (P (a y) v)) (0 : H n →L[ℝ] ℂ) 0 := by
  have ht : (Matrix.of (entries (a 0))).PosDef := by
    rw [recover_entries,ha.value]
    exact Matrix.PosDef.one
  have hf := ((hp _ ht v d).differentiableAt (by simp)).hasFDerivAt
  simpa only [Function.comp_def,recover_entries,ContinuousLinearMap.comp_zero] using
    hf.comp (0:H n) (entries_jet ha)

end ANNS.ChapterIII.Bidegree.FiberHodge
