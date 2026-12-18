module

public import Oka.DimensionVectorCriterion
public import Oka.AnalyticSetsIdentity

/-! On an irreducible set a minimum of any nonnegative weighted sum detects every individual minimum with positive weight. -/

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

variable {E : Set Y} (j : ∀ i k : ℕ, AnalyticSubset B {y | k ≤ h y i})
variable (e : ∀ y, ∃ m, Ends (h y) m) (t : ∀ y, ∀ᶠ z in 𝓝 y, h z ≤ h y)

include j e t

theorem least (r : AnalyticSets.Irreducible B E) (hp : p ∈ E) (c : ℕ → ℕ) :
    (∀ y ∈ E, weighted c (h p) ≤ weighted c (h y)) ↔
      ∀ i, 0 < c i → ∀ y ∈ E, h p i ≤ h y i := by
  constructor
  · intro u i hi
    let Z := {y | ¬ h y ≤ h p}
    have z : AnalyticSubset B Z :=
      analytic j e t (fun _ _ l hx hy => hx (l.trans hy))
    have a : E ⊆ Z ∪ {y | h p i ≤ h y i} := by
      intro y hy
      by_cases l : h y ≤ h p
      · exact Or.inr (show h p i ≤ h y i from
          ((weighted_min c (e p).choose_spec l).mp (u y hy) i hi).ge)
      · exact Or.inl l
    have w := (r.2 _ _ z (j i _) a).resolve_left (fun f => f hp le_rfl)
    exact fun _ hy => w hy
  intro u y hy
  obtain ⟨m,hm⟩ := e p
  obtain ⟨n,hn⟩ := e y
  have rm : Ends (h p) (max m n) := fun i l => hm i ((le_max_left _ _).trans l)
  have rn : Ends (h y) (max m n) := fun i l => hn i ((le_max_right _ _).trans l)
  rw [weighted_eq c rm,weighted_eq c rn]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases a : 0 < c i
  · exact Nat.mul_le_mul_left (c i) (u i a y hy)
  · rw [Nat.eq_zero_of_not_pos a,zero_mul,zero_mul]

theorem attains (r : AnalyticSets.Irreducible B E) :
    ∃ p ∈ E, ∀ y ∈ E, h p ≤ h y := by
  let c := fun _ : ℕ => 1
  obtain ⟨x,hx,hz⟩ := Nat.sInf_mem (r.1.image fun y => weighted c (h y))
  have l : ∀ y ∈ E, weighted c (h x) ≤ weighted c (h y) := by
    intro y hy
    exact (show weighted c (h x) = _ from hz).le.trans (Nat.sInf_le (mem_image_of_mem _ hy))
  exact ⟨x,hx,fun y hy i => (least j e t r hx c).mp l i Nat.one_pos y hy⟩
end Oka.Grauert.DimensionVector
