module

public import ANNS.ChapterIII.DistributionHolomorphic
public import ANNS.ChapterIII.NonnegativePartition

/-! # ANNS III.2.114. Finite decompositions of arbitrary complex tests subordinate to a cover -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open Plurisubharmonic.PotentialCurrent
open scoped Manifold

namespace Patching

variable {ι : Type} {W : ι → Opens (H n)} {K L : Set (H n)}
    {T : ∀ j,Current (W j)} {S : Current Ω}

abbrev Pieces (W : ι → Opens (H n)) (K : Set (H n)) :=
  ANNS.CompactSmoothPartition (E := H n) (fun j ↦ (W j : Set (H n))) K

def pieces (W : ι → Opens (H n)) (hk : IsCompact K) (hc : K ⊆ ⋃ j,(W j : Set (H n))) :
    Pieces W K :=
  Classical.choice (ANNS.CompactSmoothPartition.exists_of_isCompact hk
    (fun j ↦ (W j).isOpen) hc)

variable (P : Pieces W K)

def weight (j : P.Index) (z : H n) : ℂ := P.weight j z

theorem weight_support (j : P.Index) : tsupport (weight P j) ⊆ W (P.chart j) :=
  (tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) (by simp) (P.weight j)).trans (P.subordinate j)

theorem weight_compact (j : P.Index) : HasCompactSupport (weight P j) :=
  (P.compact j).comp_left (g := ((↑) : ℝ → ℂ)) (by simp)

def chopLM (Ω : Opens (H n)) (j : P.Index) : Test Ω →ₗ[ℂ] Test (W (P.chart j)) where
  toFun φ :=
    ⟨weight P j * ⇑φ,
      (Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.mp (P.weight j).contMDiff)).mul
        φ.contDiff,
      (weight_compact P j).mul_right,tsupport_mul_subset_left.trans (weight_support P j)⟩
  map_add' _ _ := TestFunction.ext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := TestFunction.ext fun _ ↦ mul_left_comm _ _ _

def chop (Ω : Opens (H n)) (j : P.Index) : Test Ω →L[ℂ] Test (W (P.chart j)) where
  toLinearMap := chopLM P Ω j
  cont := by
    apply ANNS.VectorTestFunctions.continuous_of_fixedSupport
    · intro K hK
      exact ⟨⟨_,weight_compact P j⟩,weight_support P j,fun _ ↦ tsupport_mul_subset_left⟩
    · intro K hK y
      exact (continuous_const (y := weight P j y)).mul (continuous_eval_const y)

theorem chop_apply (j : P.Index) (φ : Test Ω) :
    ⇑(chop P Ω j φ) = weight P j * ⇑φ := rfl

theorem chop_subset (j : P.Index) (φ : Test Ω) :
    tsupport (chop P Ω j φ) ⊆ tsupport φ := tsupport_mul_subset_right

end Patching

end ANNS.ChapterIII.LocalDolbeault
