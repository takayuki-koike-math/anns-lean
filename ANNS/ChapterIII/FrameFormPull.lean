module

public import ANNS.ChapterIII.CycleWindowRestriction
public import ANNS.ChapterIII.FrameNaturality

/-! # ANNS III.2.100. Naturality of the real realization of complex test tensors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

open TopologicalSpace Filter Set
open scoped ContDiff Topology TensorProduct

variable {Ω : Opens (H n)}

open Jacobian

variable {D : Opens (H n)} {F G : H n → H n} {z : H n}

theorem form_pull (h : Biholomorphic F G Ω D) (η : Field (Test D) n) (hz : z ∈ Ω) :
    form k (pullTest h η) z =
      (form k η (F z)).compContinuousLinearMap (fderiv ℝ F z) := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [form,← include_ev,pullTest_apply h η hz,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [((h.forward z hz).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact (realize_pull (fderiv ℂ F z) v _).symm

end ANNS.ChapterIII.Bidegree.Frame
