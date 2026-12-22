module

public import ANNS.ChapterIII.OrientedNormalForm

/-! # ANNS III.2.148. The support plane for a positive Levi form in normal coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary.Supporting

open Filter Metric Set ComplexTangent Hypersurface Defining NormalCoordinates
open scoped ContDiff Topology Matrix ComplexOrder
variable {m : ℕ} {x : H (m+1)} {Ω : Opens (H (m+1))} {ρ : H (m+1) → ℝ}
variable {r : Fin m → ℝ} {R : Base m → ℝ} {A : Adapted ρ x r}

theorem lower_eigenvalue (h : ∀ i, 0 < r i) : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ r i := by
  have e : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ i, c ≤ r i := eventually_all.mpr fun i =>
    (gt_mem_nhds (h i) : ∀ᶠ c in 𝓝 (0:ℝ), c < r i).filter_mono nhdsWithin_le_nhds
      |>.mono fun _ a => a.le
  exact (eventually_mem_nhdsWithin.and e).exists

theorem model_lower {c : ℝ} (b : ∀ i, c ≤ r i)
    {u : Base m} (j : u.2 = 0) : c * sizeSq u ≤ model r u := by
  rw [sizeSq,j,abs_zero,zero_pow (by decide : 2 ≠ 0),add_zero,Finset.mul_sum,model]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (b i) (sq_nonneg _)

namespace Chart

variable (a : Chart Ω ρ x r)

theorem small_error {c : ℝ} (h : 0 < c) :
    ∀ᶠ w in 𝓝 0, |a.rem (base m w)| ≤ c * sizeSq (base m w) := by
  have k : Tendsto (base m) (𝓝 0) (𝓝 0) := by simpa using (base m).continuous.tendsto 0
  filter_upwards [k.eventually (a.expansion.remainder.def h)] with w hw
  have d : 0 ≤ sizeSq (base m w) := (sq_nonneg _).trans (norm_le_size _)
  rwa [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg d] at hw

theorem supporting (h : ∀ i, 0 < r i) :
    ∀ᶠ w in 𝓝 0, a.phi w ∈ closure (Ω : Set (H (m+1))) →
      w (Fin.last m) = 0 → w = 0 := by
  obtain ⟨c,t,b⟩ := lower_eigenvalue h
  filter_upwards [a.on_closure,a.small_error (half_pos t)] with w i j u e
  have z : height m w = 0 := by rw [height_apply,e,Complex.zero_im]
  have l : (base m w).2 = 0 := by rw [base_apply,e]; rfl
  have p := i.mp u
  unfold graphHeight at p
  have d : base m w = 0 := by
    by_contra n
    have g := (sq_pos_of_pos (norm_pos_iff.mpr n)).trans_le (norm_le_size _)
    linarith [mul_pos t g,(abs_le.mp j).1,model_lower b l]
  exact (assemble_split w).symm.trans (by rw [d,z]; exact map_zero _)

theorem nonzero (s : Side Ω ρ x) (h : ∀ i, 0 < r i) :
    ∀ᶠ w in 𝓝 0, a.phi w ∈ Ω → w (Fin.last m) ≠ 0 := by
  have i := s.defines.mem
  rw [Ω.isOpen.frontier_eq] at i
  filter_upwards [a.supporting h] with w hw j k
  have e := hw (subset_closure j) k
  rw [e,a.center] at j
  exact i.2 j

end Chart

end ANNS.ChapterIII.Cartan.Boundary.Supporting
