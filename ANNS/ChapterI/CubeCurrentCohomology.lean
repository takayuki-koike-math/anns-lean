module

public import ANNS.ChapterI.CubeCurrentNormalForm

/-! # Actual LF-current cohomology of the open cube

The quotients use kernels and ranges of the continuous transpose differential.
They are indexed by test degree: top test degree is geometric current degree
zero. Nonzero differential signs do not change the existence of primitives.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace

namespace ANNS.CompactCube
open ExteriorDerivative

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]

def currentCycles (n : ℕ) : (p : ℕ) → Submodule ℂ (Current F n p)
  | 0 => ⊤
  | p+1 => (currentBoundary F n p).ker

local instance instCubeCurrentCyclesAdd (n p : ℕ) : AddCommGroup (currentCycles F n p) :=
  (currentCycles F n p).addCommGroup
local instance instCubeCurrentCyclesModule (n p : ℕ) : Module ℂ (currentCycles F n p) :=
  (currentCycles F n p).module

omit [CompleteSpace F] in
theorem mem_currentCycles (n p : ℕ) (T : Current F n p) :
    T ∈ currentCycles F n p ↔ CurrentClosed F n p T := by cases p <;> rfl

omit [CompleteSpace F] in
theorem currentBoundary_closed (n p : ℕ) (S : Current F n (p+1)) :
    CurrentClosed F n p (currentBoundary F n p S) := by
  cases p with
  | zero => trivial
  | succ p =>
    apply ContinuousLinearMap.ext
    intro η
    change S (testD (Model n) F (p+1) (domain n) (testD (Model n) F p (domain n) η))=0
    rw [testD_square,map_zero]

def boundaryToCycles (n p : ℕ) : Current F n (p+1) →ₗ[ℂ] currentCycles F n p :=
  (currentBoundary F n p).toLinearMap.codRestrict _
    (fun S ↦ (mem_currentCycles F n p _).mpr (currentBoundary_closed F n p S))

abbrev CurrentCohomology (n p : ℕ) := currentCycles F n p ⧸ (boundaryToCycles F n p).range

def currentClass (n p : ℕ) : currentCycles F n p →ₗ[ℂ] CurrentCohomology F n p :=
  (boundaryToCycles F n p).range.mkQ

theorem currentCohomology_off_top (n p : ℕ) (hp : p ≠ n) :
    Subsingleton (CurrentCohomology F n p) := by
  have hz (q : CurrentCohomology F n p) : q=0 := by
    induction q using Quotient.inductionOn with
    | h T =>
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      obtain ⟨S,hS⟩ := current_primitive_off_top F n p T.val hp
        ((mem_currentCycles F n p T.val).mp T.property)
      exact ⟨S,Subtype.ext hS⟩
  exact ⟨fun a b ↦ (hz a).trans (hz b).symm⟩

def topCurrentEvaluation (n : ℕ) : currentCycles ℂ n n →ₗ[ℂ] ℂ where
  toFun T := T.val (topTest ℂ n 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def topCurrentCohomologyEvaluation (n : ℕ) : CurrentCohomology ℂ n n →ₗ[ℂ] ℂ :=
  (boundaryToCycles ℂ n n).range.liftQ (topCurrentEvaluation n) (by
    rintro T ⟨S,rfl⟩
    change S (testD (Model n) ℂ n (domain n) (topTest ℂ n 1))=0
    rw [show testD (Model n) ℂ n (domain n) (topTest ℂ n 1)=0 from topTest_closed ℂ n 1,map_zero])

theorem topCurrentCohomologyEvaluation_bijective (n : ℕ) :
    Bijective (topCurrentCohomologyEvaluation n) := by
  constructor
  · intro a b h
    obtain ⟨T,rfl⟩ := (boundaryToCycles ℂ n n).range.mkQ_surjective a
    obtain ⟨S,rfl⟩ := (boundaryToCycles ℂ n n).range.mkQ_surjective b
    apply (Submodule.Quotient.eq _).mpr
    have hclosed := (mem_currentCycles ℂ n n (T-S).val).mp (T-S).property
    change T.val (topTest ℂ n 1)=S.val (topTest ℂ n 1) at h
    obtain ⟨R,hR⟩ := (top_current_exact_iff n (T-S).val hclosed).mpr (sub_eq_zero.mpr h)
    exact ⟨R,Subtype.ext hR⟩
  · intro c
    refine ⟨currentClass ℂ n n ⟨constantCurrent n c,
      (mem_currentCycles ℂ n n _).mpr (constantCurrent_closed n c)⟩,?_⟩
    exact constantCurrent_topTest n c

def topCurrentCohomologyEquiv (n : ℕ) : CurrentCohomology ℂ n n ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective (topCurrentCohomologyEvaluation n)
    (topCurrentCohomologyEvaluation_bijective n)

end ANNS.CompactCube
