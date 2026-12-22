module

public import ANNSUedaBridge.RadiusWeights

/-! # ANNS III.3.11. Continuity in every weighted l1 space on a larger radius locus. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

variable {p : Series} {u : ℂ}

variable {g : ℂ → ℂ} {t : ℝ}

open SiegelMajorant
variable {b a : ℕ → ℂ}

variable {i l : ℕ}

theorem dominate (hr : 0 < r) (v : r < t) (i : ℕ) :
    Summable (fun j : ℕ => (j:ℝ)^i * (r/t)^j * 2) := by
  have ht := hr.trans v
  apply Summable.mul_right
  apply summable_pow_mul_geometric_of_norm_lt_one
  rw [Real.norm_of_nonneg (div_pos hr ht).le]
  exact (div_lt_one ht).mpr v

theorem Available.entry_bound (h : Available α t) (hr : 0 < r) (i j : ℕ) :
    ‖entry α r i j‖ ≤ (j:ℝ)^i * (r/t)^j * 2 := by
  have ht := h.pos
  rw [entry_norm,moment_norm _ hr]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h.estimate j)
    (by positivity : 0 ≤ (j:ℝ)^i * (r/t)^j))
  rw [div_pow]
  field_simp

theorem Available.summable (h : Available α t) (hr : 0 < r) (v : r < t) (i : ℕ) :
    Summable (entry α r i) :=
  Summable.of_norm_bounded (dominate hr v i) (h.entry_bound hr i)

theorem Available.coordinate (h : Available α t) (hr : 0 < r) (v : r < t) (i j : ℕ) :
    row α r i j = moment α r i j := by
  let L := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 1 j
  change L (∑' n, entry α r i n) = _
  rw [L.map_tsum (h.summable hr v i),tsum_eq_single j]
  · exact lp.single_apply_self (E:=fun _ : ℕ => ℂ) 1 j (moment α r i j)
  intro k hk
  exact lp.single_apply_ne (E:=fun _ : ℕ => ℂ) 1 k (moment α r i k) (Ne.symm hk)

theorem data_continuous (h : Irrational α) (hr : 0 < r) (v : r < t) :
    ContinuousWithinAt (data r) {β | Available β t} α := by
  refine continuousWithinAt_id.prodMk ?_
  apply tendsto_pi_nhds.mpr
  intro i
  refine tendsto_tsum_of_dominated_convergence (dominate hr v i) ?_ ?_
  · exact fun j => (entry_continuous h r i j).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with β hβ
  exact Available.entry_bound hβ hr i

end Stability
end
end ANNS.ChapterIII.Dynamics
