module

public import ANNS.ChapterI.ZeroDimensionalForms

/-! # Actual compactly supported de Rham cohomology of a point

Evaluation identifies degree zero with the coefficient space. All positive
degrees vanish. The domain is any zero-dimensional real normed vector space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactPoint
open CompactDeRham ZeroDimensionalForms

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

local instance (p : ℕ) : AddCommGroup (cycles (F := F) (⊤ : Opens E) p) :=
  (cycles (F := F) (⊤ : Opens E) p).addCommGroup
local instance (p : ℕ) : Module ℂ (cycles (F := F) (⊤ : Opens E) p) :=
  (cycles (F := F) (⊤ : Opens E) p).module

def evalCycles : cycles (F := F) (⊤ : Opens E) 0 →ₗ[ℂ] F where
  toFun η := η.val 0 Fin.elim0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evalCohomology : Cohomology (F := F) (⊤ : Opens E) 0 →ₗ[ℂ] F :=
  (boundaries (F := F) (⊤ : Opens E) 0).liftQ (evalCycles E F) bot_le

def constantCycle (c : F) : cycles (F := F) (⊤ : Opens E) 0 :=
  ⟨constantTest c,differential_zero _ _ _⟩

omit [Subsingleton E] in
theorem eval_class (η : cycles (F := F) (⊤ : Opens E) 0) :
    evalCohomology E F (classOf _ 0 η)=η.val 0 Fin.elim0 := rfl

theorem eval_bijective : Bijective (evalCohomology E F) := by
  constructor
  · intro a b h
    obtain ⟨η,rfl⟩ := classOf_surjective (⊤ : Opens E) 0 a
    obtain ⟨ζ,rfl⟩ := classOf_surjective (⊤ : Opens E) 0 b
    congr 1
    apply Subtype.ext
    exact zero_test_ext h
  · intro c
    exact ⟨classOf _ 0 (constantCycle E F c),rfl⟩

def zeroEquiv : Cohomology (F := F) (⊤ : Opens E) 0 ≃ₗ[ℂ] F :=
  LinearEquiv.ofBijective (evalCohomology E F) (eval_bijective E F)

theorem positive_subsingleton (p : ℕ) : Subsingleton (Cohomology (F := F) (⊤ : Opens E) (p+1)) := by
  let : Subsingleton (cycles (F := F) (⊤ : Opens E) (p+1)) := ⟨fun η ζ ↦ by
    apply Subtype.ext
    exact (positive_test_zero _ η.val).trans (positive_test_zero _ ζ.val).symm⟩
  infer_instance

end ANNS.CompactPoint
