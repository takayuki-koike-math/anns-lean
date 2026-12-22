module

public import ANNS.ChapterIII.BumpRungeSequence

/-! # ANNS III.2.181. Global approximation with exterior points on a strongly convex end -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support
open Oka.Grauert.Convexity
variable {D : Set X} {u v w : X → ℂ} {a : Atlas A}
open Metric
variable {F : ℕ → X → ℂ} {k : ℕ}
variable {P : ℕ → Opens X} {B : ℕ → Set X}
open ComplexGeometry.AnalyticGeometry.Contraction (sublevel)
open ComplexGeometry.AnalyticGeometry.Exhaustion (Exhausts closed_levels)
open Plurisubharmonic.Space
variable {v₀ : X → ℝ} {c b : ℝ}

/-- Extension to all of X. The initial finite set need not lie in the
    first larger level. Its values are included in every subsequent estimate. -/
theorem all_levels (l : Coordinates A) (d : Continuous v₀) (e : Exhausts v₀)
    (m : ∀ b ≥ c, ∀ t ≥ b, Approximates A (sublevel d b) (sublevel d t)) :
    Approximates A (sublevel d c) ⊤ := by
  refine ⟨le_top,?_⟩
  intro u h K k i D j _ o g r hr
  obtain ⟨b,s⟩ := ((k.union j.isCompact).image d).bddAbove
  let v (n : ℕ) : ℝ := max c b + n
  let B (n : ℕ) := {x | v₀ x ≤ v n}
  let P (n : ℕ) := sublevel d (v n + 1)
  have t (n : ℕ) : c ≤ v n + 1 := by unfold v; linarith [le_max_left c b,Nat.cast_nonneg (α := ℝ) n]
  have a : K ∪ D ⊆ B 0 := by
    intro x hx
    exact (s (mem_image_of_mem v₀ hx)).trans (by simp [v])
  have q (n : ℕ) : B n ⊆ P n := fun _ hx => lt_of_le_of_lt (show v₀ _ ≤ v n from hx) (lt_add_one (v n))
  have mn (n : ℕ) : v n + 1 = v (n+1) := by simp [v,add_assoc]
  have y (n : ℕ) : (P n : Set X) ⊆ B (n+1) :=
    fun _ hx => (show v₀ _ < v n + 1 from hx).le.trans_eq (mn n)
  obtain ⟨u₁,h₁,k₁,d₁⟩ := (m c le_rfl _ (t 0)).near h k i j
    (fun _ hx => q 0 (a (Or.inr hx))) o g (half_pos hr)
  have b₁ (n : ℕ) : Approximates A (P n) (P (n+1)) :=
    m _ (t n) _ ((mn n).trans_le (lt_add_one _).le)
  have b₂ (x : X) : ∃ n, x ∈ P n := by
    obtain ⟨n,w⟩ := exists_nat_gt (v₀ x - max c b)
    exact ⟨n,show v₀ x < max c b + n + 1 by linarith⟩
  obtain ⟨w,l₁,l₂⟩ := continue_on l b₁ (fun n => closed_levels e d (v n)) q y b₂ h₁
    (half_pos hr)
  exact ⟨w,l₁,fun x hx => norm_step (l₂ _ (a (Or.inl hx))) (k₁ _ hx),
    fun x hx => norm_step (l₂ _ (a (Or.inr hx))) (d₁ _ hx)⟩

/-- Runge approximation from any level enclosing the failure of
    strictness. No critical values need to be discarded. -/
theorem global_approximation [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (p : Atlas A) (l : Coordinates A) (d : Continuous v₀) (e : Exhausts v₀)
    (s : ∀ x, c ≤ v₀ x → CkStrictAt A 2 v₀ x) :
    Approximates A (sublevel d c) ⊤ :=
  all_levels l d e fun _ i _ j => interval p l d e (fun x q => s x (i.trans q.1)) j

end ANNS.ChapterIII.Bumping.Runge

