module

public import ANNS.ChapterI.CompactPartitionSplitting
public import ANNS.ChapterI.EuclideanCurrentComplex

/-! # The actual LF-current Mayer-Vietoris short exact sequence

The maps are restriction and difference of restrictions. Continuous
partition operators construct a right inverse and glue compatible currents.
No extension of distributions or LF dual-exactness theorem is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Set Function TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CurrentMayerVietoris
open CompactDeRham CompactFormInclusion EuclideanCurrents

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U V : Opens E) (p : ℕ)

def restriction (h : U ≤ V) : Current (F := F) V p →L[ℂ] Current (F := F) U p :=
  Distribution.extend (inclusionCLM U V h)

def pairRestriction : Current (F := F) (U ⊔ V) p →L[ℂ]
    (Current (F := F) U p × Current (F := F) V p) :=
  (restriction U (U ⊔ V) p le_sup_left).prod (restriction V (U ⊔ V) p le_sup_right)

def difference : (Current (F := F) U p × Current (F := F) V p) →L[ℂ]
    Current (F := F) (U ⊓ V) p :=
  (restriction (U ⊓ V) U p inf_le_left).comp (ContinuousLinearMap.fst ℂ _ _)-
    (restriction (U ⊓ V) V p inf_le_right).comp (ContinuousLinearMap.snd ℂ _ _)

def evaluatePair (T : Current (F := F) U p × Current (F := F) V p) :
    StrongDual ℂ (Space (F := F) U p × Space (F := F) V p) :=
  T.1.comp (ContinuousLinearMap.fst ℂ _ _)+T.2.comp (ContinuousLinearMap.snd ℂ _ _)

theorem difference_pairRestriction (T : Current (F := F) (U ⊔ V) p) :
    difference U V p (pairRestriction U V p T)=0 := by
  apply ContinuousLinearMap.ext
  intro η
  change T (inclusion U (U ⊔ V) le_sup_left (inclusion (U ⊓ V) U inf_le_left η))-
    T (inclusion V (U ⊔ V) le_sup_right (inclusion (U ⊓ V) V inf_le_right η))=0
  exact sub_self _

variable [CompleteSpace F] (P : CompactMayerVietoris.Partition U V)

def glue : (Current (F := F) U p × Current (F := F) V p) →L[ℂ]
    Current (F := F) (U ⊔ V) p :=
  (Distribution.extend (relativeWeightedCLM U (U ⊔ V) P.left P.left_smooth P.left_zero)).comp
      (ContinuousLinearMap.fst ℂ _ _)+
    (Distribution.extend (relativeWeightedCLM V (U ⊔ V) P.right P.right_smooth P.right_zero)).comp
      (ContinuousLinearMap.snd ℂ _ _)

def lift : Current (F := F) (U ⊓ V) p →L[ℂ]
    (Current (F := F) U p × Current (F := F) V p) :=
  (Distribution.extend (CompactMayerVietoris.overlapLeft U V P p)).prod
    (-Distribution.extend (CompactMayerVietoris.overlapRight U V P p))

theorem difference_lift (T : Current (F := F) (U ⊓ V) p) :
    difference U V p (lift U V p P T)=T := by
  apply ContinuousLinearMap.ext
  intro η
  have h := congrArg T (CompactMayerVietoris.retract_antiDiagonal U V P p η)
  change T (CompactMayerVietoris.overlapLeft U V P p (inclusion (U ⊓ V) U inf_le_left η)-
    CompactMayerVietoris.overlapRight U V P p (-inclusion (U ⊓ V) V inf_le_right η))=T η at h
  rw [map_sub,map_neg,map_neg] at h
  exact h

theorem glue_on_pair (T : Current (F := F) U p × Current (F := F) V p)
    (hT : difference U V p T=0) (η : Space (F := F) U p × Space (F := F) V p) :
    glue U V p P T (CompactMayerVietoris.sumCLM U V p η)=evaluatePair U V p T η := by
  have h := congrArg (evaluatePair U V p T) (CompactMayerVietoris.decomposition U V P p η)
  rw [map_add] at h
  have hz : evaluatePair U V p T
      (CompactMayerVietoris.antiDiagonal U V p (CompactMayerVietoris.retract U V P p η))=0 := by
    change T.1 (inclusion (U ⊓ V) U inf_le_left (CompactMayerVietoris.retract U V P p η))+
      T.2 (-inclusion (U ⊓ V) V inf_le_right (CompactMayerVietoris.retract U V P p η))=0
    rw [map_neg,← sub_eq_add_neg]
    exact congrArg (fun S : Current (F := F) (U ⊓ V) p ↦ S (CompactMayerVietoris.retract U V P p η)) hT
  rw [hz,zero_add] at h
  exact h

theorem pairRestriction_glue (T : Current (F := F) U p × Current (F := F) V p)
    (hT : difference U V p T=0) : pairRestriction U V p (glue U V p P T)=T := by
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro η
    have h := glue_on_pair U V p P T hT (η,0)
    change glue U V p P T (inclusion U (U ⊔ V) le_sup_left η+
      inclusion V (U ⊔ V) le_sup_right 0)=T.1 η+T.2 0 at h
    rw [map_zero,add_zero,map_zero,add_zero] at h
    exact h
  · apply ContinuousLinearMap.ext
    intro η
    have h := glue_on_pair U V p P T hT (0,η)
    change glue U V p P T (inclusion U (U ⊔ V) le_sup_left 0+
      inclusion V (U ⊔ V) le_sup_right η)=T.1 0+T.2 η at h
    rw [map_zero,zero_add,map_zero,zero_add] at h
    exact h

theorem glue_pairRestriction (T : Current (F := F) (U ⊔ V) p) :
    glue U V p P (pairRestriction U V p T)=T := by
  apply ContinuousLinearMap.ext
  intro η
  change T (inclusion U (U ⊔ V) le_sup_left
      (relativeWeightedCLM U (U ⊔ V) P.left P.left_smooth P.left_zero η))+
    T (inclusion V (U ⊔ V) le_sup_right
      (relativeWeightedCLM V (U ⊔ V) P.right P.right_smooth P.right_zero η))=T η
  rw [← map_add]
  exact congrArg T (CompactMayerVietoris.sum_split U V P p η)

include P in
theorem pairRestriction_injective : Injective (pairRestriction (F := F) U V p) :=
  (show LeftInverse (glue U V p P) (pairRestriction U V p) from glue_pairRestriction U V p P).injective

include P in
theorem difference_surjective : Surjective (difference (F := F) U V p) :=
  (show RightInverse (lift U V p P) (difference U V p) from difference_lift U V p P).surjective

include P in
theorem range_pairRestriction : (pairRestriction (F := F) U V p).range=(difference (F := F) U V p).ker := by
  ext T
  constructor
  · rintro ⟨S,rfl⟩
    exact difference_pairRestriction U V p S
  · intro hT
    exact ⟨glue U V p P T,pairRestriction_glue U V p P T hT⟩

theorem short_exact [FiniteDimensional ℝ E] :
    Injective (pairRestriction (F := F) U V p) ∧
      (pairRestriction (F := F) U V p).range=(difference (F := F) U V p).ker ∧
      Surjective (difference (F := F) U V p) :=
  ⟨pairRestriction_injective U V p (CompactMayerVietoris.partition U V),
    range_pairRestriction U V p (CompactMayerVietoris.partition U V),
    difference_surjective U V p (CompactMayerVietoris.partition U V)⟩

end ANNS.CurrentMayerVietoris
