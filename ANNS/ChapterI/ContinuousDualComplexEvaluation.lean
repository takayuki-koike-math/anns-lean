module

public import ANNS.ChapterI.ContinuousDualComplexMaps
public import ANNS.ChapterI.NonnegativeCohomologyMaps

/-! # Evaluation of actual current classes on actual test cohomology

No finite-dimensionality, closed-range or duality assumption is used to
construct this pairing. Both quotient descents are proved, including degree
zero. Its naturality is actual transpose evaluation, rather than a choice of
an abstract vector-space isomorphism.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace ANNS.ContinuousDualComplex

variable {C : ℕ → Type*} [∀ p,AddCommGroup (C p)] [∀ p,Module ℂ (C p)]
    [∀ p,TopologicalSpace (C p)] (d : ∀ p,C p →L[ℂ] C (p+1))
    (hd : ∀ p,(d (p+1)).comp (d p)=0)

local instance evaluationCycleAdd (p : ℕ) : AddCommGroup (cycles d p) := (cycles d p).addCommGroup
local instance evaluationCycleModule (p : ℕ) : Module ℂ (cycles d p) := (cycles d p).module

def testD (p : ℕ) : C p →ₗ[ℂ] C (p+1) := (d p).toLinearMap

include hd in
theorem testD_square (p : ℕ) (η : C p) : testD d (p+1) (testD d p η)=0 :=
  congrArg (fun L : C p →L[ℂ] C (p+2) ↦ L η) (hd p)

def cycleEvaluation (p : ℕ) (T : cycles d p) :
    NonnegativeCohomology.Cohomology (testD d) (testD_square d hd) p →ₗ[ℂ] ℂ :=
  (NonnegativeCohomology.boundaries (testD d) (testD_square d hd) p).liftQ
    (T.val.toLinearMap.comp (NonnegativeCohomology.cycles (testD d) p).subtype) (by
      cases p with
      | zero => exact bot_le
      | succ p =>
        rintro _ ⟨η,rfl⟩
        change T.val (d p η)=0
        exact congrArg (fun S : Current (C := C) p ↦ S η)
          (show differential d p T.val=0 from T.property))

theorem cycleEvaluation_classOf (p : ℕ) (T : cycles d p)
    (η : NonnegativeCohomology.cycles (testD d) p) :
    cycleEvaluation d hd p T (NonnegativeCohomology.classOf _ (testD_square d hd) p η)=
      T.val η.val := rfl

def cycleEvaluationLM (p : ℕ) : cycles d p →ₗ[ℂ]
    Module.Dual ℂ (NonnegativeCohomology.Cohomology (testD d) (testD_square d hd) p) where
  toFun := cycleEvaluation d hd p
  map_add' S T := by
    apply LinearMap.ext
    intro x
    obtain ⟨η,rfl⟩ := (NonnegativeCohomology.boundaries (testD d) (testD_square d hd) p).mkQ_surjective x
    rfl
  map_smul' z T := by
    apply LinearMap.ext
    intro x
    obtain ⟨η,rfl⟩ := (NonnegativeCohomology.boundaries (testD d) (testD_square d hd) p).mkQ_surjective x
    rfl

theorem cycleEvaluation_boundary (p : ℕ) (T : Current (C := C) (p+1)) :
    cycleEvaluationLM d hd p (boundary d hd p T)=0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨η,rfl⟩ := (NonnegativeCohomology.boundaries (testD d) (testD_square d hd) p).mkQ_surjective x
  change T (d p η.val)=0
  rw [show d p η.val=0 from η.property,map_zero]

def evaluation (p : ℕ) : Cohomology d hd p →ₗ[ℂ]
    Module.Dual ℂ (NonnegativeCohomology.Cohomology (testD d) (testD_square d hd) p) :=
  (boundary d hd p).range.liftQ (cycleEvaluationLM d hd p) (by
    rintro _ ⟨T,rfl⟩
    exact cycleEvaluation_boundary d hd p T)

theorem evaluation_classOf (p : ℕ) (T : cycles d p)
    (η : NonnegativeCohomology.cycles (testD d) p) :
    evaluation d hd p (classOf d hd p T)
      (NonnegativeCohomology.classOf _ (testD_square d hd) p η)=T.val η.val := rfl

variable {D : ℕ → Type*} [∀ p,AddCommGroup (D p)] [∀ p,Module ℂ (D p)]
    [∀ p,TopologicalSpace (D p)] (δ : ∀ p,D p →L[ℂ] D (p+1))
    (hδ : ∀ p,(δ (p+1)).comp (δ p)=0) (f : ∀ p,C p →L[ℂ] D p)
    (hf : ∀ p η,δ p (f p η)=f (p+1) (d p η))

theorem evaluation_natural (p : ℕ) (T : Cohomology δ hδ p)
    (x : NonnegativeCohomology.Cohomology (testD d) (testD_square d hd) p) :
    evaluation d hd p (cohomologyMap d δ hd hδ f hf p T) x=
      evaluation δ hδ p T
        (NonnegativeCohomology.cohomologyMap (testD d) (testD_square d hd)
          (testD δ) (testD_square δ hδ) (fun k ↦ (f k).toLinearMap)
          (fun k η ↦ (hf k η).symm) p x) := by
  obtain ⟨T,rfl⟩ := classOf_surjective δ hδ p T
  obtain ⟨η,rfl⟩ := (NonnegativeCohomology.boundaries (testD d) (testD_square d hd) p).mkQ_surjective x
  rfl

end ANNS.ContinuousDualComplex
