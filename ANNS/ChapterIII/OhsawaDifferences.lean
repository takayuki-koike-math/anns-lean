module

public import ANNS.ChapterIII.OhsawaBaire

/-! # ANNS III.2.196. A series of small differences fills a neighborhood of zero. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1830000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4800
open Filter Set Function Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def factor (i : ℕ) := ((1/2 : ℂ)^i)

theorem factor_ne (i : ℕ) : factor i ≠ 0 := by
  unfold factor
  exact pow_ne_zero _ (by norm_num)

theorem factor_norm (i : ℕ) : ‖factor i‖ = (1/2 : ℝ)^i := by
  simp [factor]

def seriesSum {V : Type} [AddCommGroup V] [Module ℂ V] (x y : ℕ → V) (m : ℕ) : V :=
  ∑ i ∈ Finset.range m, factor i • (x i - y i)

theorem difference_series (S : ℕ → Set E) (h : ∀ i, ¬ IsMeagre (S i)) :
    ∀ᶠ z : E in 𝓝 0, ∃ x y : ℕ → E, (∀ i, x i ∈ S i ∧ y i ∈ S i) ∧
      Tendsto (seriesSum x y) atTop (𝓝 z) := by
  obtain ⟨v,hv⟩ := (𝓝 (0 : E)).exists_antitone_basis
  let R (i : ℕ) := {z | ∃ x ∈ S i, ∃ y ∈ S i, factor i • (x-y) = z}
  have hn (i : ℕ) : ∃ V : Set E, V ⊆ closure (R i) ∩ v i ∧ IsOpen V ∧ 0 ∈ V :=
    mem_nhds_iff.mp (inter_mem (scaled_differences (h i) (factor_ne i)) (hv.mem i))
  choose V m o w using hn
  filter_upwards [(o 0).eventually_mem (w 0)] with z hz
  have step (i : ℕ) (t : ↥(V i)) : ∃ a ∈ R i, t.val-a ∈ V (i+1) := by
    have k : {a : E | t.val-a ∈ V (i+1)} ∈ 𝓝 t.val :=
      ((o (i+1)).preimage (continuous_const.sub continuous_id)).mem_nhds (by
        change t.val-t.val ∈ V (i+1)
        rw [sub_self]
        exact w _)
    obtain ⟨a,f,g⟩ := mem_closure_iff_nhds.mp (m i t.property).1 _ k
    exact ⟨a,g,f⟩
  let r : ∀ i, ↥(V i) := Nat.rec ⟨z,hz⟩ (fun i t =>
    ⟨t.val-(step i t).choose,(step i t).choose_spec.2⟩)
  choose x hx y hy e using fun i => (step i (r i)).choose_spec.1
  have eq (i : ℕ) : seriesSum x y i = z - (r i).val := by
    induction i with
    | zero => change seriesSum x y 0 = z-z; simp [seriesSum]
    | succ i ih =>
      have s : (r (i+1)).val = (r i).val - (step i (r i)).choose := rfl
      rw [s,← e i,seriesSum,Finset.sum_range_succ,← seriesSum,ih]
      abel
  refine ⟨x,y,fun i => ⟨hx i,hy i⟩,?_⟩
  have d : Tendsto (fun i => (r i).val) atTop (𝓝 0) := by
    apply hv.toHasBasis.tendsto_right_iff.mpr
    intro i _
    filter_upwards [eventually_ge_atTop i] with j hj using hv.antitone hj (m j (r j).property).2
  rw [funext eq]
  simpa only [sub_zero] using (tendsto_const_nhds (x := z)).sub d

end ANNS.ChapterIII.Ohsawa.ClosedRange

