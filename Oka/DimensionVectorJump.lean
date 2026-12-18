module

public import Oka.DimensionVectorFinite

/-! An arbitrary upward closed condition on the attained dimension vectors cuts out an analytic subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVector
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {h : Y → ℕ → ℕ} {p : Y} {m : ℕ} {v w : ℕ → ℕ}

variable (j : ∀ i k : ℕ, AnalyticSubset B {y | k ≤ h y i})
variable (e : ∀ y, ∃ m, Ends (h y) m) (t : ∀ y, ∀ᶠ z in 𝓝 y, h z ≤ h y)

include j in
theorem lower_bound (ev : Ends v m) (p : Y) :
    EquationsAt B {y | v ≤ h y} p := by
  have w : EquationsAt B (⋂ i : Fin m, {y | v i.val ≤ h y i.val}) p :=
    EquationsAt.finite_inter fun i => analytic_iff_equations.mp (j i.val _) p
  apply w.congr
  filter_upwards with y
  simp only [mem_iInter,mem_ofPred_eq]
  refine ⟨fun r i => ?_,fun r i => r i.val⟩
  by_cases hi : i < m
  · exact r ⟨i,hi⟩
  · rw [ev i (le_of_not_gt hi)]
    exact Nat.zero_le _

include j e t
theorem analytic {E : Set Y} (a : ∀ x y : Y, h x ≤ h y → x ∈ E → y ∈ E) :
    AnalyticSubset B E := by
  apply analytic_iff_equations.mpr
  intro p
  obtain ⟨m,w⟩ := e p
  let F := (h '' E) ∩ Set.Iic (h p)
  have f : F.Finite := w.finite.subset inter_subset_right
  let _ : Fintype F := f.fintype
  have r : EquationsAt B (⋃ v : F, {y | v.val ≤ h y}) p :=
    EquationsAt.finite_union fun v => lower_bound j (w.mono v.property.2) p
  apply r.congr
  filter_upwards [t p] with y hy
  rw [mem_iUnion]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨x,hx,he⟩ := v.property.1
    exact a x y (he.le.trans hv) hx
  · exact fun hE => ⟨⟨h y,⟨mem_image_of_mem h hE,hy⟩⟩,show h y ≤ h y from le_rfl⟩

theorem monotone_locus (P : (ℕ → ℕ) → Prop) (hp : Monotone P) :
    AnalyticSubset B {y | P (h y)} :=
  analytic j e t (fun _ _ hxy => hp hxy)
end Oka.Grauert.DimensionVector
