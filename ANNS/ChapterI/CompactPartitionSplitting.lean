module

public import ANNS.ChapterI.CompactWeightedTopology
public import ANNS.ChapterI.OpenFormMayerVietoris

/-! # A continuous degreewise splitting of compact Mayer-Vietoris

The partition is constructed on the open union by mathlib. Its two weights
produce continuous splitting and retraction operators on the actual LF
test-form spaces. The splitting is degreewise, not a cochain map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactMayerVietoris
open CompactDeRham CompactFormInclusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U V : Opens E)

structure Partition where
  left : E → ℝ
  right : E → ℝ
  left_smooth : ContDiffOn ℝ ∞ left (U ⊔ V)
  right_smooth : ContDiffOn ℝ ∞ right (U ⊔ V)
  sum_one : ∀ x ∈ U ⊔ V,left x+right x=1
  left_zero : ∀ x ∈ U ⊔ V,x ∉ U → left=ᶠ[𝓝 x] 0
  right_zero : ∀ x ∈ U ⊔ V,x ∉ V → right=ᶠ[𝓝 x] 0

def partition [FiniteDimensional ℝ E] : Partition U V := Classical.choice (by
  obtain ⟨ρ,σ,hρ,hσ,h1,hρ0,hσ0⟩ := OpenFormRestriction.two_partition U V
  exact ⟨⟨ρ,σ,hρ,hσ,h1,hρ0,hσ0⟩⟩)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F] (P : Partition U V) (p : ℕ)

def sumCLM : (Space (F := F) U p × Space (F := F) V p) →L[ℂ] Space (F := F) (U ⊔ V) p :=
  (inclusionCLM U (U ⊔ V) le_sup_left).comp (ContinuousLinearMap.fst ℂ _ _)+
    (inclusionCLM V (U ⊔ V) le_sup_right).comp (ContinuousLinearMap.snd ℂ _ _)

def antiDiagonal : Space (F := F) (U ⊓ V) p →L[ℂ]
    (Space (F := F) U p × Space (F := F) V p) :=
  (inclusionCLM (U ⊓ V) U inf_le_left).prod (-inclusionCLM (U ⊓ V) V inf_le_right)

def split : Space (F := F) (U ⊔ V) p →L[ℂ] (Space (F := F) U p × Space (F := F) V p) :=
  (relativeWeightedCLM U (U ⊔ V) P.left P.left_smooth P.left_zero).prod
    (relativeWeightedCLM V (U ⊔ V) P.right P.right_smooth P.right_zero)

def overlapLeft : Space (F := F) U p →L[ℂ] Space (F := F) (U ⊓ V) p :=
  relativeWeightedCLM (U ⊓ V) U P.right (P.right_smooth.mono le_sup_left)
    (fun x hx h ↦ P.right_zero x (Or.inl hx) (fun hV ↦ h ⟨hx,hV⟩))

def overlapRight : Space (F := F) V p →L[ℂ] Space (F := F) (U ⊓ V) p :=
  relativeWeightedCLM (U ⊓ V) V P.left (P.left_smooth.mono le_sup_right)
    (fun x hx h ↦ P.left_zero x (Or.inr hx) (fun hU ↦ h ⟨hU,hx⟩))

def retract : (Space (F := F) U p × Space (F := F) V p) →L[ℂ] Space (F := F) (U ⊓ V) p :=
  (overlapLeft U V P p).comp (ContinuousLinearMap.fst ℂ _ _)-
    (overlapRight U V P p).comp (ContinuousLinearMap.snd ℂ _ _)

theorem sum_split (η : Space (F := F) (U ⊔ V) p) : sumCLM U V p (split U V P p η)=η := by
  apply TestFunction.ext
  intro x
  change P.left x • η x+P.right x • η x=η x
  by_cases hx : x ∈ U ⊔ V
  · rw [← add_smul,P.sum_one x hx,one_smul]
  · rw [η.zero_on_compl hx]
    simp

theorem retract_antiDiagonal (η : Space (F := F) (U ⊓ V) p) :
    retract U V P p (antiDiagonal U V p η)=η := by
  apply TestFunction.ext
  intro x
  change P.right x • η x-P.left x • (-η x)=η x
  by_cases hx : x ∈ U ⊔ V
  · rw [smul_neg,sub_neg_eq_add,← add_smul,add_comm (P.right x),P.sum_one x hx,one_smul]
  · rw [η.zero_on_compl (fun h ↦ hx (Or.inl h.1))]
    simp

omit [CompleteSpace F] in
theorem sum_antiDiagonal (η : Space (F := F) (U ⊓ V) p) : sumCLM U V p (antiDiagonal U V p η)=0 := by
  apply TestFunction.ext
  intro x
  exact add_neg_cancel (η x)

theorem decomposition (z : Space (F := F) U p × Space (F := F) V p) :
    antiDiagonal U V p (retract U V P p z)+split U V P p (sumCLM U V p z)=z := by
  apply Prod.ext
  · apply TestFunction.ext
    intro x
    change (P.right x • z.1 x-P.left x • z.2 x)+P.left x • (z.1 x+z.2 x)=z.1 x
    calc
      _ = (P.left x+P.right x) • z.1 x := by module
      _ = z.1 x := by
        by_cases hx : x ∈ U ⊔ V
        · rw [P.sum_one x hx,one_smul]
        · rw [z.1.zero_on_compl (fun h ↦ hx (Or.inl h))]
          simp
  · apply TestFunction.ext
    intro x
    change -(P.right x • z.1 x-P.left x • z.2 x)+P.right x • (z.1 x+z.2 x)=z.2 x
    calc
      _ = (P.left x+P.right x) • z.2 x := by module
      _ = z.2 x := by
        by_cases hx : x ∈ U ⊔ V
        · rw [P.sum_one x hx,one_smul]
        · rw [z.2.zero_on_compl (fun h ↦ hx (Or.inr h))]
          simp

end ANNS.CompactMayerVietoris
