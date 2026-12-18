module

public import Oka.FibreLevelsFiltration

/-! The number of iterations at a point is bounded by any local numerical test strictly increasing at each change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreLevels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan DimensionVector
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {h : Y → ℕ → ℕ} {p : Y} {m : ℕ} {v w : ℕ → ℕ}
variable {E : Set Y} (j : ∀ i k : ℕ, AnalyticSubset B {y | k ≤ h y i})
variable (e : ∀ y, ∃ m, Ends (h y) m) (t : ∀ y, ∀ᶠ z in 𝓝 y, h z ≤ h y)

variable {s : Y → ℕ} (step : ∀ p, ∀ᶠ y in 𝓝 p, h y ≠ h p → s y < s p)

include step in
theorem height {n : ℕ} (hp : p ∈ level h E n) : n ≤ s p := by
  induction n generalizing p with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_contra l
    apply hp.2
    filter_upwards [step p] with y hy he
    exact by_contra fun ne => l (Nat.succ_le_of_lt ((ih he).trans_lt (hy ne)))

theorem total_step (e : ∀ y, ∃ m, Ends (h y) m) (t : ∀ y, ∀ᶠ z in 𝓝 y, h z ≤ h y) (p : Y) :
    ∀ᶠ y in 𝓝 p, h y ≠ h p →
      weighted (fun _ => 1) (h y) < weighted (fun _ => 1) (h p) := by
  filter_upwards [t p] with y l ne
  have z := (e p).choose_spec
  exact lt_of_le_of_ne (weighted_le _ z l)
    (fun hv => ne (funext fun i => (weighted_eq_iff _ z l).mp hv i Nat.one_pos))

theorem unique_layer (e : ∀ y, ∃ m, Ends (h y) m) (t : ∀ y, ∀ᶠ z in 𝓝 y, h z ≤ h y)
    (hp : p ∈ E) : ∃! n, p ∈ layer h E n := by
  have d : ∃ n, p ∉ level h E n :=
    ⟨weighted (fun _ => 1) (h p) + 1,fun w => Nat.not_succ_le_self _ (height (total_step e t) w)⟩
  have v := Nat.find_spec d
  have k : Nat.find d ≠ 0 := fun i => v (i.symm ▸ (show p ∈ level h E 0 from hp))
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero k
  rw [hn] at v
  have x : p ∈ layer h E n :=
    ⟨by_contra fun r => Nat.not_succ_le_self n (hn ▸ Nat.find_min' d r),v⟩
  refine ⟨n,x,fun m hm => ?_⟩
  rcases lt_trichotomy m n with a|a|a
  · exact (disjoint_left.mp (disjoint_layers a) hm x).elim
  · exact a
  · exact (disjoint_left.mp (disjoint_layers a) x hm).elim

include e t in
theorem locally_finite_layers (E : Set Y) : LocallyFinite (layer h E) := by
  intro p
  let c := fun _ : ℕ => 1
  refine ⟨{y | h y ≤ h p},t p,(finite_Iic (weighted c (h p))).subset ?_⟩
  rintro n ⟨y,hy,k⟩
  exact (height (total_step e t) hy.1).trans (weighted_le c (e p).choose_spec k)
end Oka.Grauert.FibreLevels
