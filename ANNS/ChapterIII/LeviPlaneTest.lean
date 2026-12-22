module

public import ANNS.ChapterIII.SmoothTestHessian

/-! # ANNS III.2.100. The restriction of a semipositive smooth complex Hessian to a complex p-frame -/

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

theorem positive_product {w : Alg n} (hw : StrongAt k w) (hp : k+q=p)
    (L : H p →L[ℂ] H n) (A : Matrix (Fin q) (Fin n) ℂ) :
    0 ≤ Frame.sample L (w * test A) := by
  subst p
  obtain ⟨m,c,f,hc,rfl⟩ := hw
  rw [Finset.sum_mul,map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [smul_mul_assoc,test,pair_append,map_smul,smul_eq_mul,Frame.sample_apply]
  exact mul_nonneg ((nonneg_iff_coeff _).mpr ⟨_,hc i,rfl⟩)
    (test_nonneg L (Matrix.of (Fin.append (f i) A.row)))

theorem positive_test (hp : 0 < p) (L : H p →L[ℂ] H n)
    (hg : ContDiffOn ℝ ∞ g Ω) (hs : Psh Ω (Plane.ofReal g))
    {A : H n → Matrix (Fin (p-1)) (Fin n) ℂ} (hA : SmoothRows Ω A)
    {φ : Test Ω} (hφ : ∀ y,0 ≤ φ y) (y : H n) :
    0 ≤ Frame.sample L (ev y (multiply (smoothForm hg) (rowTest hA φ))) := by
  by_cases hy : y ∈ Ω
  · rw [ev_multiply,← include_ev,rowTest_apply hA φ hy,mul_smul_comm,map_smul,smul_eq_mul]
    exact mul_nonneg (hφ _) (positive_product (smoothForm_positive hg hs hy) (by omega) L _)
  rw [ev_zero _ hy,map_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
