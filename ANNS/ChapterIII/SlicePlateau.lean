module

public import ANNS.ChapterIII.SliceDolbeault

/-! # ANNS III.2.114. A polydisc cutoff flat in every transverse variable on the relevant tubes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open ANNS.ChapterII.CauchyOperator OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

structure Window (Ω V : Opens (H n)) where
  le : V ≤ Ω
  χ : Test Ω
  one : ∀ z ∈ V,χ z = 1
  flat : ∀ ⦃i j : Fin n⦄,i ≠ j → ∀ z ∈ V,∀ w : ℂ,Db χ (z+w • e i) (e j) = 0

theorem Db_line_flat (hf : ContDiff ℝ ∞ f) (j : Fin n) (z : H n)
    (he : line j f z =ᶠ[𝓝 0] fun _ ↦ f z) : Db f z (e j) = 0 := by
  have hl := (hasFDerivAt_zero_of_eventually_const (𝕜 := ℝ) _ he).fderiv
  have hx := line_dir j hf z 0 1
  have hy := line_dir j hf z 0 Complex.I
  simp only [hl,zero_apply,zero_smul,add_zero,one_smul] at hx hy
  rw [Db,← hx,← hy]
  simp

variable {r R : ℝ} (a : H n) (hr : 0 < r) (hR : r < R)

def singleWindow (b : ℂ) (hr : 0 < r) (hR : r < R) : ContDiffBump b :=
  ⟨r,R,hr,hR⟩

def productWindow (a : H n) (hr : 0 < r) (hR : r < R) (z : H n) : ℂ :=
  ∏ j : Fin n,(singleWindow (a j) hr hR (z j) : ℂ)

theorem product_smooth : ContDiff ℝ ∞ (productWindow a hr hR) := by
  unfold productWindow
  apply contDiff_prod
  intro j _
  exact Complex.ofRealCLM.contDiff.comp ((singleWindow (a j) hr hR).contDiff.comp
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) j))

theorem window_one (hz : z ∈ ball a r) : productWindow a hr hR z = 1 := by
  apply Finset.prod_eq_one
  intro j _
  have he : dist (z j) (a j) < r := by
    rw [dist_eq_norm]
    exact (norm_le_pi_norm (z-a) j).trans_lt (mem_ball_iff_norm.mp hz)
  rw [(singleWindow (a j) hr hR).one_of_mem_closedBall
    (show z j ∈ closedBall (a j) r from he.le),Complex.ofReal_one]

theorem window_support : tsupport (productWindow a hr hR) ⊆ closedBall a R := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall_iff_norm,pi_norm_le_iff_of_nonneg (hr.le.trans hR.le)]
  intro j
  change ‖z j - a j‖ ≤ R
  rw [← dist_eq_norm]
  by_contra! h
  apply hz
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by
    rw [(singleWindow (a j) hr hR).zero_of_le_dist h.le,Complex.ofReal_zero])

end ANNS.ChapterIII.LocalDolbeault
