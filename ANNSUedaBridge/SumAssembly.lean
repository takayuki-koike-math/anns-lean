module

public import ANNSUedaBridge.SumPair

/-! # ANNS IV.1.28. Continuity of a map given on all summands. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open DirectSum
namespace Sequence
variable (A : Sequence)

open scoped Sequence

variable {F : Type*} [AddCommGroup F] [Module ℂ F] (f : ∀ i,A.E i →ₗ[ℂ] F)

def assemble : A.SumSpace →ₗ[ℂ] F := DirectSum.toModule ℂ ℕ F f

theorem assemble_single (i : ℕ) (x : A.E i) :
    A.assemble f (A.single i x) = f i x := DirectSum.toModule_lof ℂ (φ:=f) i x

variable [TopologicalSpace F]

theorem continuous_assemble [PolynormableSpace ℂ F] (hf : ∀ i,Continuous (f i)) :
    Continuous (A.assemble f) := by
  apply (A.final_sum _).mpr
  intro i
  rw [show (A.assemble f).comp (A.single i) = f i from LinearMap.ext (A.assemble_single f i)]
  exact hf i

/-- Real target criterion, in particular when the target is another direct sum. -/
theorem assemble_real [Module ℝ F] [IsScalarTower ℝ ℂ F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    (hf : ∀ i,Continuous (f i)) : Continuous (A.assemble f) := by
  apply (ANNS.LocallyConvexFinal.continuous_iff A.injReal
    ((A.assemble f).restrictScalars ℝ)).mpr
  intro i
  exact (hf i).congr (fun x => (A.assemble_single f i x).symm)

end Sequence

end
end ANNS.ChapterIV.JetTopology
