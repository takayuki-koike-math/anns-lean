module

public import ANNS.ChapterII.LocalDRTransport
public import ANNS.ChapterI.BundleCurrentPresheaf
public import ANNS.ChapterI.BundleOpenWeightedContinuity
public import ANNS.ChapterI.ManifoldCoverPartition

/-! # ANNS II.3.65, II.3.73. Multiplication of LF currents is the transpose of test multiplication. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}

namespace OpenCurrents
open Bundle BundleOpenCurrent

variable {r : ℕ} {F : X → Type} [∀ x,AddCommGroup (F x)] [∀ x,Module ℂ (F x)]
    [∀ x,TopologicalSpace (F x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) F)]
    [FiberBundle (Fin r → ℂ) F] [VectorBundle ℂ (Fin r → ℂ) F]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) F) [T2Space X]

def mulTest (U : Opens X) (a : (smooth E X).ring ⊤) :
    C.OpenTestSpace U →L[ℂ] C.OpenTestSpace U :=
  C.openWeightedCLM U (glob a) (glob_smooth a).contMDiffOn U (fun _ h k ↦ (k h).elim)

theorem mulTest_glue (U : Opens X) (a : (smooth E X).ring ⊤)
    (f : C.OpenTestSpace U) (x : X) :
    C.glue (mulTest C U a f).val x = glob a x • C.glue f.val x :=
  C.openWeightedCLM_glue _ _ _ _ _ f x

def multiply (U : Opens X) (a : (smooth E X).ring ⊤) :
    Current C U →ₗ[ℂ] Current C U :=
  (Distribution.extend (mulTest C U a)).toLinearMap

theorem multiply_apply (U : Opens X) (a : (smooth E X).ring ⊤)
    (T : Current C U) (f : C.OpenTestSpace U) :
    multiply C U a T f = T (mulTest C U a f) := rfl

theorem mulTest_congr (U : Opens X) (a b : (smooth E X).ring ⊤)
    (h : Set.EqOn (glob a) (glob b) U) (f : C.OpenTestSpace U) :
    mulTest C U a f = mulTest C U b f := by
  apply C.openTest_ext
  intro x
  rw [mulTest_glue,mulTest_glue]
  by_cases hx : x ∈ U
  · rw [h hx]
  · rw [C.openTest_zero_outside U f hx,smul_zero,smul_zero]

theorem mulTest_add (U : Opens X) (a b : (smooth E X).ring ⊤)
    (f : C.OpenTestSpace U) :
    mulTest C U (a+b) f = mulTest C U a f + mulTest C U b f := by
  apply C.openTest_ext
  intro x
  rw [C.openTest_glue_add,mulTest_glue,mulTest_glue,mulTest_glue]
  exact add_smul (glob a x) (glob b x) _

theorem mulTest_mul (U : Opens X) (a b : (smooth E X).ring ⊤)
    (f : C.OpenTestSpace U) :
    mulTest C U (a*b) f = mulTest C U b (mulTest C U a f) := by
  apply C.openTest_ext
  intro x
  rw [mulTest_glue,mulTest_glue,mulTest_glue]
  exact (mul_smul (glob a x) (glob b x) _).trans (smul_comm _ _ _)

theorem mulTest_const (U : Opens X) (z : ℂ) (f : C.OpenTestSpace U) :
    mulTest C U (constant E X z) f = z • f := by
  apply C.openTest_ext
  intro x
  rw [mulTest_glue]
  exact ((C.globalEvaluation x).map_smul z f.val).symm

theorem mulTest_res (i : V ≤ U) (a : (smooth E X).ring ⊤) (f : C.OpenTestSpace V) :
    mulTest C U a (C.openInclusion V U i f) = C.openInclusion V U i (mulTest C V a f) := by
  apply C.openTest_ext
  intro x
  rw [C.openInclusion_val,mulTest_glue,mulTest_glue,C.openInclusion_val]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [SigmaCompactSpace X]

def weights : Weights E (presheaf C) where
  glues := glues_of_augmentation _ (fun U ↦ presheaf_augmentationExact C U
    (ManifoldCoverPartition.partition (E := E) U))
  act := multiply C
  congr U a b h T := ContinuousLinearMap.ext fun f ↦
    congrArg (show Current C U from T) (mulTest_congr C U a b h f)
  add U a b T := ContinuousLinearMap.ext fun f ↦
    (congrArg (show Current C U from T) (mulTest_add C U a b f)).trans
      (map_add (show Current C U from T) _ _)
  mul U a b T := ContinuousLinearMap.ext fun f ↦
    congrArg (show Current C U from T) (mulTest_mul C U a b f)
  const U z T := ContinuousLinearMap.ext fun f ↦
    (congrArg (show Current C U from T) (mulTest_const C U z f)).trans
      (map_smul (show Current C U from T) _ _)
  natural {_ U} i a T := ContinuousLinearMap.ext fun f ↦
    congrArg (show Current C U from T) (mulTest_res C i a f)

end OpenCurrents

end ANNS.ChapterII.LocalDeRham
