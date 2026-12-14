module

public import ANNS.ChapterI.BundleOpenSplitting
public import ANNS.ChapterI.DistributionExtension

/-! # I.8.53: the actual native bundle LF-current Mayer-Vietoris sequence

The maps are restriction and difference of restrictions. Continuous
partition operators construct a right inverse and glue compatible currents.
No extension of distributions or LF dual-exactness theorem is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace Bundle
open scoped ContDiff Manifold

namespace ANNS.BundleOpenCurrent


variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) B)

abbrev Current (U : Opens M) := StrongDual ℂ (C.OpenTestSpace U)

variable (U V : Opens M)

def restriction (h : U ≤ V) : Current C V →L[ℂ] Current C U :=
  Distribution.extend (C.openInclusion U V h)

def pairRestriction : Current C (U ⊔ V) →L[ℂ]
    (Current C U × Current C V) :=
  (restriction C U (U ⊔ V) le_sup_left).prod (restriction C V (U ⊔ V) le_sup_right)

def difference : (Current C U × Current C V) →L[ℂ]
    Current C (U ⊓ V) :=
  (restriction C (U ⊓ V) U inf_le_left).comp (ContinuousLinearMap.fst ℂ _ _)-
    (restriction C (U ⊓ V) V inf_le_right).comp (ContinuousLinearMap.snd ℂ _ _)

def evaluatePair (T : Current C U × Current C V) :
    StrongDual ℂ (C.OpenTestSpace U × C.OpenTestSpace V) :=
  T.1.comp (ContinuousLinearMap.fst ℂ _ _)+T.2.comp (ContinuousLinearMap.snd ℂ _ _)

theorem difference_pairRestriction (T : Current C (U ⊔ V)) :
    difference C U V (pairRestriction C U V T)=0 := by
  apply ContinuousLinearMap.ext
  intro η
  change T (C.openInclusion U (U ⊔ V) le_sup_left (C.openInclusion (U ⊓ V) U inf_le_left η))-
    T (C.openInclusion V (U ⊔ V) le_sup_right (C.openInclusion (U ⊓ V) V inf_le_right η))=0
  exact sub_self _

variable [T2Space M] (P : ManifoldOpenPartitions.Partition (E := E) U V)

def glue : (Current C U × Current C V) →L[ℂ]
    Current C (U ⊔ V) :=
  (Distribution.extend (BundleOpenSplitting.leftWeight C U V P)).comp
      (ContinuousLinearMap.fst ℂ _ _)+
    (Distribution.extend (BundleOpenSplitting.rightWeight C U V P)).comp
      (ContinuousLinearMap.snd ℂ _ _)

def lift : Current C (U ⊓ V) →L[ℂ]
    (Current C U × Current C V) :=
  (Distribution.extend (BundleOpenSplitting.overlapLeft C U V P)).prod
    (-Distribution.extend (BundleOpenSplitting.overlapRight C U V P))

theorem difference_lift (T : Current C (U ⊓ V)) :
    difference C U V (lift C U V P T)=T := by
  apply ContinuousLinearMap.ext
  intro η
  have h := congrArg T (BundleOpenSplitting.retract_antiDiagonal C U V P η)
  change T (BundleOpenSplitting.overlapLeft C U V P (C.openInclusion (U ⊓ V) U inf_le_left η)-
    BundleOpenSplitting.overlapRight C U V P (-C.openInclusion (U ⊓ V) V inf_le_right η))=T η at h
  rw [map_sub,map_neg,map_neg] at h
  exact h

theorem glue_on_pair (T : Current C U × Current C V)
    (hT : difference C U V T=0) (η : C.OpenTestSpace U × C.OpenTestSpace V) :
    glue C U V P T (BundleOpenSplitting.sum C U V η)=evaluatePair C U V T η := by
  have h := congrArg (evaluatePair C U V T) (BundleOpenSplitting.decomposition C U V P η)
  rw [map_add] at h
  have hz : evaluatePair C U V T
      (BundleOpenSplitting.antiDiagonal C U V (BundleOpenSplitting.retract C U V P η))=0 := by
    change T.1 (C.openInclusion (U ⊓ V) U inf_le_left (BundleOpenSplitting.retract C U V P η))+
      T.2 (-C.openInclusion (U ⊓ V) V inf_le_right (BundleOpenSplitting.retract C U V P η))=0
    rw [map_neg,← sub_eq_add_neg]
    exact congrArg (fun S : Current C (U ⊓ V) ↦ S (BundleOpenSplitting.retract C U V P η)) hT
  rw [hz,zero_add] at h
  exact h

theorem pairRestriction_glue (T : Current C U × Current C V)
    (hT : difference C U V T=0) : pairRestriction C U V (glue C U V P T)=T := by
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro η
    have h := glue_on_pair C U V P T hT (η,0)
    change glue C U V P T (C.openInclusion U (U ⊔ V) le_sup_left η+
      C.openInclusion V (U ⊔ V) le_sup_right 0)=T.1 η+T.2 0 at h
    rw [map_zero,add_zero,map_zero,add_zero] at h
    exact h
  · apply ContinuousLinearMap.ext
    intro η
    have h := glue_on_pair C U V P T hT (0,η)
    change glue C U V P T (C.openInclusion U (U ⊔ V) le_sup_left 0+
      C.openInclusion V (U ⊔ V) le_sup_right η)=T.1 0+T.2 η at h
    rw [map_zero,zero_add,map_zero,zero_add] at h
    exact h

theorem glue_pairRestriction (T : Current C (U ⊔ V)) :
    glue C U V P (pairRestriction C U V T)=T := by
  apply ContinuousLinearMap.ext
  intro η
  change T (C.openInclusion U (U ⊔ V) le_sup_left
      (BundleOpenSplitting.leftWeight C U V P η))+
    T (C.openInclusion V (U ⊔ V) le_sup_right
      (BundleOpenSplitting.rightWeight C U V P η))=T η
  rw [← map_add]
  exact congrArg T (BundleOpenSplitting.sum_split C U V P η)

include P in
theorem pairRestriction_injective : Injective (pairRestriction C U V) :=
  (show LeftInverse (glue C U V P) (pairRestriction C U V) from glue_pairRestriction C U V P).injective

include P in
theorem difference_surjective : Surjective (difference C U V) :=
  (show RightInverse (lift C U V P) (difference C U V) from difference_lift C U V P).surjective

include P in
theorem range_pairRestriction : (pairRestriction C U V).range=(difference C U V).ker := by
  ext T
  constructor
  · rintro ⟨S,rfl⟩
    exact difference_pairRestriction C U V S
  · intro hT
    exact ⟨glue C U V P T,pairRestriction_glue C U V P T hT⟩

theorem short_exact [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [SigmaCompactSpace M] :
    Injective (pairRestriction C U V) ∧
      (pairRestriction C U V).range=(difference C U V).ker ∧
      Surjective (difference C U V) :=
  ⟨pairRestriction_injective C U V (ManifoldOpenPartitions.partition (E := E) U V),
    range_pairRestriction C U V (ManifoldOpenPartitions.partition (E := E) U V),
    difference_surjective C U V (ManifoldOpenPartitions.partition (E := E) U V)⟩

end ANNS.BundleOpenCurrent
