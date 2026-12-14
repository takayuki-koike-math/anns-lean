module

public import ANNS.ChapterI.GreeneWeightedBound

/-! # Local solution operator on the full real L² space
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

variable {n : ℕ} {U K : Set (Chart n)} {x : Chart n}
    {f g : Chart n → ℝ} {F G : Chart n → ℂ}

namespace Divergence
variable {P : Divergence n}

variable (D : Compacts (Chart n))
abbrev Tests (D : Compacts (Chart n)) := ContDiffMapSupportedIn (Chart n) ℝ ⊤ D
abbrev Hilbert (n : ℕ) := Lp ℝ 2 (volume : Measure (Chart n))

def valueTest : Tests D →ₗ[ℝ] Hilbert n where
  toFun f := ltwo volume f
  map_add' f g := (ltwo volume).map_add f g
  map_smul' c f := (ltwo volume).map_smul c f

def imageTest (h : P.Good U) (ho : IsOpen U) (hd : (D : Set (Chart n)) ⊆ U) :
    Tests D →ₗ[ℝ] Hilbert n where
  toFun f := ltwo volume (P.weighted f)
  map_add' f g := by
    rw [← map_add]
    apply congrArg
    funext y
    by_cases hy : y ∈ U
    · change P.weighted (fun z ↦ f z + g z) y = P.weighted f y + P.weighted g y
      rw [Divergence.weighted,h.delta_add ho f.contDiff.contDiffOn g.contDiff.contDiffOn hy,mul_add]
      rfl
    · have hz (v : Tests D) : P.weighted v y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun e ↦ hy (hd (v.tsupport_subset (P.weighted_support v e))))
      rw [hz,Pi.add_apply,hz,hz,add_zero]
  map_smul' c f := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg
    funext y
    by_cases hy : y ∈ U
    · change P.weighted (fun z ↦ c * f z) y = c * P.weighted f y
      rw [Divergence.weighted,h.delta_scale ho f.contDiff.contDiffOn c hy,Divergence.weighted,
        mul_left_comm]
    · have hz (v : Tests D) : P.weighted v y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun e ↦ hy (hd (v.tsupport_subset (P.weighted_support v e))))
      rw [hz,Pi.smul_apply,hz,smul_zero]

/-- The solver imposes no boundary values. Its values away from the chosen
neighbourhood of x play no role. -/
structure Solver (P : Divergence n) (D : Compacts (Chart n)) where
  op : Hilbert n →L[ℝ] Hilbert n
  test (g : Hilbert n) (f : Tests D) : inner ℝ (op g) (ltwo volume (P.weighted f)) =
    inner ℝ g (ltwo volume f)

theorem Good.local_solver (h : P.Good U) (ho : IsOpen U) (hx : x ∈ U) (i : Fin n) :
    ∃ D : Compacts (Chart n),x ∈ interior (D : Set (Chart n)) ∧
      (D : Set (Chart n)) ⊆ U ∧ Nonempty (Solver P D) := by
  obtain ⟨w,hw,hc,hs,hp,hb⟩ := h.barrier ho hx i
  have H : U ∩ {y | 0 < w y} ∩ {y | 1 < P.weighted w y} ∈ 𝓝 x :=
    inter_mem (inter_mem (ho.mem_nhds hx) (hw.continuous.continuousAt (lt_mem_nhds hp)))
      ((h.weighted_test ho hw hs).continuous.continuousAt (lt_mem_nhds hb))
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp H
  let K : Compacts (Chart n) := ⟨Metric.closedBall x r,isCompact_closedBall x r⟩
  have ht : (K : Set (Chart n)) ⊆ U := fun _ hz ↦ (hr' hz).1.1
  obtain ⟨c,hm⟩ := K.isCompact.exists_bound_of_continuousOn hw.continuous.continuousOn
  have hh : ∀ f,‖valueTest K f‖ ≤ 2 * |c| * ‖imageTest K h ho ht f‖ := by
    intro f
    exact h.estimate_on ho hw hc hs ht (fun _ hz ↦ (hr' hz).1.2.le)
      (fun _ hz ↦ (hr' hz).2.le) (abs_nonneg c)
      (fun z hz ↦ (Real.norm_eq_abs _).symm.trans_le ((hm z hz).trans (le_abs_self _)))
      f.contDiff f.hasCompactSupport f.tsupport_subset
  obtain ⟨G,hG⟩ := weak_inverse hh
  exact ⟨K,Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr),ht,⟨⟨G,hG⟩⟩⟩

end Divergence

end ANNS.GreeneWu
