module

public import ANNS.ChapterIII.SlicePlateau

/-! # ANNS III.2.114. Simultaneous transverse flatness and shrinkage at an arbitrary point -/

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

variable (a : H n) {r R : ℝ} (hr : 0 < r) (hR : r < R)

theorem window_flat (hij : i ≠ j) (hz : z ∈ ball a r) (w : ℂ) :
    Db (productWindow a hr hR) (z+w • e i) (e j) = 0 := by
  let y := z + w • e i
  have hy : y j ∈ ball (a j) r := by
    have he : y j = z j := by simp [y,e,Pi.single_eq_of_ne hij.symm]
    rw [he,mem_ball_iff_norm]
    exact (norm_le_pi_norm (z-a) j).trans_lt (mem_ball_iff_norm.mp hz)
  apply Db_line_flat (product_smooth a hr hR)
  have hc : Continuous (fun t : ℂ ↦ (y + t • e j) j) := by fun_prop
  have hn : (fun t : ℂ ↦ (y + t • e j) j) 0 ∈ ball (a j) r := by simpa using hy
  filter_upwards [hc.continuousAt (isOpen_ball.mem_nhds hn)] with t ht
  change productWindow a hr hR (y+t • e j) = productWindow a hr hR y
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k = j
  · subst k
    rw [(singleWindow (a j) hr hR).one_of_mem_closedBall (ball_subset_closedBall ht),
      (singleWindow (a j) hr hR).one_of_mem_closedBall (ball_subset_closedBall hy)]
  simp [e,Pi.single_eq_of_ne hk]

theorem window_exists (ha : a ∈ Ω) :
    ∃ V : Opens (H n),a ∈ V ∧ Nonempty (Window Ω V) := by
  obtain ⟨R,hR,he⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds ha)
  obtain ⟨r,hr,hr'⟩ := exists_between hR
  have hs := window_support a hr hr'
  let χ : Test Ω := ⟨productWindow a hr hr',product_smooth a hr hr',
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,hs.trans he⟩
  exact ⟨⟨ball a r,isOpen_ball⟩,mem_ball_self hr,⟨⟨fun _ hz ↦
    he (ball_subset_closedBall ((ball_subset_ball hr'.le) hz)),χ,
    fun _ hz ↦ window_one a hr hr' hz,fun _ _ hij _ hz ↦ window_flat a hr hr' hij hz⟩⟩⟩

end ANNS.ChapterIII.LocalDolbeault
