module

public import ANNS.ChapterI.BundleOpenWeightedContinuity
public import ANNS.ChapterI.ManifoldOpenPartitions

/-! # Continuous native bundle test-space Mayer-Vietoris splitting

These are actual multiplication and zero-extension operators. Their
identities hold on the underlying native section in every fiber.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.BundleOpenSplitting
open SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) B) [T2Space M]
    (U V : Opens M) (P : ManifoldOpenPartitions.Partition (E := E) U V)

def sum : (C.OpenTestSpace U × C.OpenTestSpace V) →L[ℂ] C.OpenTestSpace (U ⊔ V) :=
  (C.openInclusion U (U ⊔ V) le_sup_left).comp (ContinuousLinearMap.fst ℂ _ _)+
    (C.openInclusion V (U ⊔ V) le_sup_right).comp (ContinuousLinearMap.snd ℂ _ _)

def antiDiagonal : C.OpenTestSpace (U ⊓ V) →L[ℂ] C.OpenTestSpace U × C.OpenTestSpace V :=
  (C.openInclusion (U ⊓ V) U inf_le_left).prod (-C.openInclusion (U ⊓ V) V inf_le_right)

def leftWeight : C.OpenTestSpace (U ⊔ V) →L[ℂ] C.OpenTestSpace U :=
  C.openWeightedCLM (U ⊔ V) P.left P.left_smooth U P.left_zero

def rightWeight : C.OpenTestSpace (U ⊔ V) →L[ℂ] C.OpenTestSpace V :=
  C.openWeightedCLM (U ⊔ V) P.right P.right_smooth V P.right_zero

def split : C.OpenTestSpace (U ⊔ V) →L[ℂ] C.OpenTestSpace U × C.OpenTestSpace V :=
  (leftWeight C U V P).prod (rightWeight C U V P)

def overlapLeft : C.OpenTestSpace U →L[ℂ] C.OpenTestSpace (U ⊓ V) :=
  C.openWeightedCLM U P.right (P.right_smooth.mono le_sup_left) (U ⊓ V)
    (fun x hx h ↦ P.right_zero x (Or.inl hx) (fun hV ↦ h ⟨hx,hV⟩))

def overlapRight : C.OpenTestSpace V →L[ℂ] C.OpenTestSpace (U ⊓ V) :=
  C.openWeightedCLM V P.left (P.left_smooth.mono le_sup_right) (U ⊓ V)
    (fun x hx h ↦ P.left_zero x (Or.inr hx) (fun hU ↦ h ⟨hU,hx⟩))

def retract : (C.OpenTestSpace U × C.OpenTestSpace V) →L[ℂ] C.OpenTestSpace (U ⊓ V) :=
  (overlapLeft C U V P).comp (ContinuousLinearMap.fst ℂ _ _)-
    (overlapRight C U V P).comp (ContinuousLinearMap.snd ℂ _ _)

omit [T2Space M] in
theorem sum_glue (f : C.OpenTestSpace U × C.OpenTestSpace V) (x : M) :
    C.glue (sum C U V f).val x=C.glue f.1.val x+C.glue f.2.val x := by
  change C.globalEvaluation x (f.1.val+f.2.val)=_
  exact (C.globalEvaluation x).map_add _ _

theorem leftWeight_glue (f : C.OpenTestSpace (U ⊔ V)) (x : M) :
    C.glue (leftWeight C U V P f).val x=P.left x • C.glue f.val x :=
  C.openWeightedCLM_glue _ _ _ _ _ f x

theorem rightWeight_glue (f : C.OpenTestSpace (U ⊔ V)) (x : M) :
    C.glue (rightWeight C U V P f).val x=P.right x • C.glue f.val x :=
  C.openWeightedCLM_glue _ _ _ _ _ f x

theorem overlapLeft_glue (f : C.OpenTestSpace U) (x : M) :
    C.glue (overlapLeft C U V P f).val x=P.right x • C.glue f.val x :=
  C.openWeightedCLM_glue _ _ _ _ _ f x

theorem overlapRight_glue (f : C.OpenTestSpace V) (x : M) :
    C.glue (overlapRight C U V P f).val x=P.left x • C.glue f.val x :=
  C.openWeightedCLM_glue _ _ _ _ _ f x

theorem retract_glue (f : C.OpenTestSpace U × C.OpenTestSpace V) (x : M) :
    C.glue (retract C U V P f).val x=P.right x • C.glue f.1.val x-P.left x • C.glue f.2.val x := by
  change C.glue (overlapLeft C U V P f.1-overlapRight C U V P f.2).val x=_
  rw [C.openTest_glue_sub,overlapLeft_glue,overlapRight_glue]

theorem sum_split (f : C.OpenTestSpace (U ⊔ V)) : sum C U V (split C U V P f)=f := by
  apply C.openTest_ext
  intro x
  rw [sum_glue]
  change C.glue (leftWeight C U V P f).val x+C.glue (rightWeight C U V P f).val x=_
  rw [leftWeight_glue,rightWeight_glue,← add_smul]
  by_cases hx : x ∈ U ⊔ V
  · rw [P.sum_one x hx,one_smul]
  · rw [C.openTest_zero_outside (U ⊔ V) f hx,smul_zero]

theorem retract_antiDiagonal (f : C.OpenTestSpace (U ⊓ V)) : retract C U V P (antiDiagonal C U V f)=f := by
  apply C.openTest_ext
  intro x
  rw [retract_glue]
  change P.right x • C.glue f.val x-P.left x • C.glue (-C.openInclusion (U ⊓ V) V inf_le_right f).val x=_
  rw [C.openTest_glue_neg,C.openInclusion_val,smul_neg,sub_neg_eq_add,← add_smul,add_comm (P.right x)]
  by_cases hx : x ∈ U ⊔ V
  · rw [P.sum_one x hx,one_smul]
  · rw [C.openTest_zero_outside (U ⊓ V) f (fun h ↦ hx (Or.inl h.1)),smul_zero]

omit [T2Space M] in
theorem sum_antiDiagonal (f : C.OpenTestSpace (U ⊓ V)) : sum C U V (antiDiagonal C U V f)=0 := by
  apply C.openTest_ext
  intro x
  rw [sum_glue]
  change C.glue f.val x+C.glue (-C.openInclusion (U ⊓ V) V inf_le_right f).val x=_
  rw [C.openTest_glue_neg,C.openInclusion_val,C.openTest_glue_zero,add_neg_cancel]

theorem decomposition (f : C.OpenTestSpace U × C.OpenTestSpace V) :
    antiDiagonal C U V (retract C U V P f)+split C U V P (sum C U V f)=f := by
  apply Prod.ext
  · apply C.openTest_ext
    intro x
    change C.glue (C.openInclusion (U ⊓ V) U inf_le_left (retract C U V P f)+
      leftWeight C U V P (sum C U V f)).val x=C.glue f.1.val x
    rw [C.openTest_glue_add,C.openInclusion_val,retract_glue,leftWeight_glue,sum_glue]
    calc
      _ = (P.left x+P.right x) • C.glue f.1.val x := by module
      _ = _ := by
        by_cases hx : x ∈ U ⊔ V
        · rw [P.sum_one x hx,one_smul]
        · rw [C.openTest_zero_outside U f.1 (fun h ↦ hx (Or.inl h)),smul_zero]
  · apply C.openTest_ext
    intro x
    change C.glue (-C.openInclusion (U ⊓ V) V inf_le_right (retract C U V P f)+
      rightWeight C U V P (sum C U V f)).val x=C.glue f.2.val x
    rw [C.openTest_glue_add,C.openTest_glue_neg,C.openInclusion_val,retract_glue,rightWeight_glue,sum_glue]
    calc
      _ = (P.left x+P.right x) • C.glue f.2.val x := by module
      _ = _ := by
        by_cases hx : x ∈ U ⊔ V
        · rw [P.sum_one x hx,one_smul]
        · rw [C.openTest_zero_outside V f.2 (fun h ↦ hx (Or.inr h)),smul_zero]

end ANNS.BundleOpenSplitting
