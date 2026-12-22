module

public import ANNS.ChapterIII.SeparatingRowTests

/-! # ANNS III.2.103, 118. Positivity and Stokes give an actual real closed positive coefficient current -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

open TopologicalSpace Filter Set
open scoped ContDiff Topology TensorProduct

variable {Ω : Opens (H n)}

open TensorProduct
variable {T : Field (Test Ω) n →ₗ[ℂ] ℂ}


open ComplexGeometry.AnalyticGeometry.Integration.Lelong
open Plurisubharmonic.Representation
open MeasureTheory

namespace Localization

variable {A : H n → Matrix (Fin p) (Fin n) ℂ}

def rowLinear (hA : SmoothRows Ω A) : Test Ω →ₗ[ℂ] Field (Test Ω) n where
  toFun := rowTest hA
  map_add' φ ψ := by
    apply includeForm_injective
    apply evaluate_ext
    intro z hz
    rw [map_add,map_add,rowTest_apply hA _ hz,rowTest_apply hA φ hz,rowTest_apply hA ψ hz]
    exact add_smul _ _ _
  map_smul' c φ := by
    apply includeForm_injective
    apply evaluate_ext
    intro z hz
    rw [map_smul,map_smul,rowTest_apply hA _ hz,rowTest_apply hA φ hz]
    exact mul_smul c (φ z) (test (A z))

def Positive (T : Field (Test Ω) n →ₗ[ℂ] ℂ) : Prop :=
  ∀ (A : H n → Matrix (Fin (n-1)) (Fin n) ℂ) (hA : SmoothRows Ω A),
    Nonnegative (T.comp (rowLinear hA))

theorem Positive.measure (h : Positive T)
    {A : H n → Matrix (Fin (n-1)) (Fin n) ℂ} (hA : SmoothRows Ω A) :
    IsPositiveMeasure Ω (fun φ ↦ T (rowTest hA φ)) :=
  (positive_iff (L := T.comp (rowLinear hA))).mpr (h A hA)

theorem Positive.rows (h : Positive T) (β : H n ≃L[ℂ] ℂ × H (n-1)) :
    IsPositiveMeasure Ω (fun φ ↦ T (φ ⊗ₜ[ℂ] test (projRows β))) := by
  have he := h.measure (A := fun _ ↦ projRows β) (fun _ _ ↦ contDiffOn_const)
  simp only [rowTest_const] at he
  exact he

theorem real_of_positive {S : Field (Current Ω) n} (ht : S ∈ forms (Current Ω) n 1 1)
    (hp : NonnegativeTests (n-1) S) : barField (barCurrent Ω) S = S := by
  apply rowAction_separates (LocalDolbeault.bar_degree _ ht) ht
  intro β φ
  have hm := hp (fun _ ↦ projRows β) (fun _ _ ↦ contDiffOn_const)
  simp only [rowTest_const] at hm
  rw [rowAction,rowAction,rowTest_const,action_bar,barField_basic,test,bar_pair]
  exact (congrArg (starRingEnd ℂ) (hm.conjugate φ)).trans (starRingEnd_self_apply _)

theorem components (hn : 0 < n) (ht : Bidimension (n-1) (n-1) T) (hs : Stokes T)
    (hp : Positive T) :
    ∃ S, Plurisubharmonic.PotentialCurrent.ClosedPositive S ∧ action Ω S = T := by
  have hc := automatic hn ht hp.rows
  have h := reconstruct_type hc ht
  rw [show n-(n-1) = 1 by omega] at h
  have hp' : NonnegativeTests (n-1) (reconstruct hc) := by
    intro A hA
    rw [action_reconstruct]
    exact hp.measure hA
  refine ⟨_,⟨h,?_,hp',real_of_positive h hp'⟩,action_reconstruct hc⟩
  exact (congrArg₂ (· + ·) (closed_reconstruct hc ht hs .hol)
    (closed_reconstruct hc ht hs .anti)).trans (zero_add _)

end Localization

end ANNS.ChapterIII.Bidegree.Frame
