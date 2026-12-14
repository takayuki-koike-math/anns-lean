module

public import ANNS.ChapterI.ConnectionFormAction
public import ANNS.ChapterI.EuclideanCurrentDifferential

/-! # A smooth connection matrix acts continuously on tests and on currents

On a trivial coefficient bundle the operator is the actual formula `d + A ∧`.
The LF continuity and support inclusion are proved, not hypotheses. Its signed
transpose is continuous for the strong dual topology. This does not identify
an arbitrary-bundle formal adjoint or assert square-zero for a curved connection.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology TopologicalSpace
open scoped ContDiff

namespace ANNS.ConnectionForms
open ExteriorDerivative

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (p : ℕ) (U : Opens E)
    (A : E → OneForm E F) (hA : ContDiff ℝ ∞ A)

def testConnection : Tests E F p U →L[ℂ] Tests E F (p+1) U :=
  testD E F p U + TestFunction.bilinLeftCLM (action E F p) hA

theorem testConnection_apply (η : Tests E F p U) (x : E) :
    testConnection E F p U A hA η x=extDeriv η x+action E F p (η x) (A x) := by
  change testD E F p U η x+action E F p (η x) (A x)=_
  rw [testD_apply]

theorem testConnection_apply_frame (η : Tests E F p U) (x : E) (v : Fin (p+1) → E) :
    testConnection E F p U A hA η x v=
      extDeriv η x v+∑ i : Fin (p+1),((-1 : ℤ)^i.val) • A x (v i) (η x (i.removeNth v)) := by
  rw [testConnection_apply,ContinuousAlternatingMap.add_apply,action_apply]

theorem testConnection_support (η : Tests E F p U) :
    tsupport (testConnection E F p U A hA η) ⊆ tsupport η := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  have hη : η x=0 := notMem_support.mp (fun h ↦ hn (subset_tsupport η h))
  have hd : testD E F p U η x=0 := notMem_support.mp
    (fun h ↦ hn (testD_support E F p U η (subset_tsupport _ h)))
  apply hx
  change testD E F p U η x+action E F p (η x) (A x)=0
  rw [hd,hη,map_zero,zero_apply,add_zero]

def currentConnection (q : ℕ) :
    StrongDual ℂ (Tests E F (p+1) U) →L[ℂ] StrongDual ℂ (Tests E F p U) :=
  ((-1 : ℂ)^(q+1)) • Distribution.extend (testConnection E F p U A hA)

theorem currentConnection_apply (q : ℕ) (T : StrongDual ℂ (Tests E F (p+1) U))
    (η : Tests E F p U) :
    currentConnection E F p U A hA q T η=(-1 : ℂ)^(q+1)*T (testConnection E F p U A hA η) := rfl

theorem testConnection_zero :
    testConnection E F p U (fun _ ↦ 0) contDiff_const=testD E F p U := by
  ext η x
  rw [testConnection_apply,testD_apply,map_zero,add_zero]

end ANNS.ConnectionForms
