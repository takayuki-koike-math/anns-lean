module

public import ANNS.ChapterIII.LeviPlaneTest
public import ANNS.ChapterIII.FamilyByParts

/-! # ANNS III.2.100. Positivity on variable smooth rows and representation by actual measures -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

open Bidegree.WithFrame Bidegree.WithFrame.Connection Hypersurface

variable {x : H n}

open Plurisubharmonic.Representation

def rowsLM {A : H n → Matrix (Fin q) (Fin n) ℂ} (hA : SmoothRows Ω A) :
    Test Ω →ₗ[ℂ] Field (Test Ω) n where
  toFun := rowTest hA
  map_add' φ ψ := by
    apply includeForm_injective Ω
    apply evaluate_ext
    intro y hy
    rw [rowTest_apply _ _ hy,map_add,map_add,rowTest_apply _ _ hy,rowTest_apply _ _ hy]
    exact add_smul _ _ _
  map_smul' c φ := by
    apply includeForm_injective Ω
    apply evaluate_ext
    intro y hy
    rw [rowTest_apply _ _ hy,RingHom.id_apply,map_smul,map_smul,rowTest_apply _ _ hy]
    exact mul_smul _ _ _

theorem measure_test (S : Field (Current Ω) n) (q : ℕ)
    (h : ∀ (A : H n → Matrix (Fin q) (Fin n) ℂ) (hA : SmoothRows Ω A)
      (φ : Test Ω), (∀ y,0 ≤ φ y) → 0 ≤ action Ω S (rowTest hA φ)) :
    NonnegativeTests q S := by
  intro A hA
  apply (positive_iff (L := (action Ω S).comp (rowsLM hA))).mpr
  intro ψ hψ
  exact h A hA _ (complexify_nonneg hψ)

namespace Family

variable (P : Family p n)

theorem smooth_positive (hp : 0 < p) (hs : Stokes (P.functional Ω P.one))
    (hm : P.L1 g) (hg : ContDiffOn ℝ ∞ g Ω) (h : Psh Ω (Plane.ofReal g)) :
    NonnegativeTests (p-1) (Frame.dd (P.weighted Ω hm)) := by
  apply measure_test
  intro A hA φ hφ
  rw [P.smooth_wedge hs hm hg,functional_apply]
  apply Finset.sum_nonneg
  intro i _
  let Q := P.sheet i
  change 0 ≤ ∫ z in Q.box, Q.atPoint (fun _ ↦ 1) (multiply (smoothForm hg) (rowTest hA φ)) z
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem Q.compact.measurableSet] with z hz
  rw [Piece.atPoint,Complex.ofReal_one,mul_one]
  exact mul_nonneg ((nonneg_iff_coeff _).mpr ⟨_,Q.nonneg z hz,rfl⟩)
    (positive_test hp (Q.L z) hg h hA hφ _)

end Family

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
