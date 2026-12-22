module

public import ANNS.ChapterIII.BumpRungeLimit

/-! # ANNS III.2.181. Continuation along an increasing sequence of Runge pairs -/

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

theorem next (m : ∀ n, Approximates A (P n) (P (n+1)))
    (c : ∀ n, IsCompact (B n)) (i : ∀ n, B n ⊆ P n)
    (h : Hol A (P 0) u) (z : 0 < r) :
    ∃ F : ℕ → X → ℂ, F 0 = u ∧ (∀ n, Hol A (P n) (F n)) ∧
      ∀ n, ∀ x ∈ B n, ‖F (n+1) x - F n x‖ ≤ r * (1/2:ℝ)^n := by
  let E (n : ℕ) := {f : X → ℂ // Hol A (P n) f}
  have e (n : ℕ) (f : E n) :
      ∃ g : E (n+1), ∀ x ∈ B n, ‖g.val x - f.val x‖ ≤ r * (1/2:ℝ)^n := by
    obtain ⟨w,l,t,_⟩ := (m n).near f.property (c n) (i n) finite_empty (empty_subset _)
      (disjoint_empty _) (fun _ => 0) (by positivity : 0 < r * (1/2:ℝ)^n)
    exact ⟨⟨w,l⟩,t⟩
  choose f hf using e
  let g : ∀ n, E n := Nat.rec (motive := E) ⟨u,h⟩ f
  exact ⟨fun n => (g n).val,rfl,fun n => (g n).property,fun n => hf n (g n)⟩

theorem continue_on (l : Coordinates A) (m : ∀ n, Approximates A (P n) (P (n+1)))
    (c : ∀ n, IsCompact (B n)) (i : ∀ n, B n ⊆ P n) (j : ∀ n, (P n : Set X) ⊆ B (n+1))
    (o : ∀ x : X, ∃ n, x ∈ P n) (h : Hol A (P 0) u) (z : 0 < r) :
    ∃ w : X → ℂ, Hol A ⊤ w ∧ ∀ x ∈ B 0, ‖w x - u x‖ ≤ r := by
  obtain ⟨F,f,p,t⟩ := next m c i h (half_pos z)
  have a : Monotone P := monotone_nat_of_le_succ fun n => (m n).le
  have b : Monotone B := monotone_nat_of_le_succ fun n => (i n).trans (j n)
  refine ⟨pointLimit F,hol_local ?_,fun x hx => ?_⟩
  · intro x _
    obtain ⟨k,hx⟩ := o x
    have q := uniform_tail (F := F) (K := (P k : Set X)) (k := k+1) (half_pos z).le
      (fun n hn y hy => t n y (b hn (j k hy)))
    refine ⟨P k,le_top,hx,uniform_limit l (fun n => (p (n+(k+1))).mono (a ?_)) q⟩
    omega
  have q := geometric_bound (F := F) (k := 0) x (half_pos z).le
    (fun n hn => t n x (b hn hx)) 0
  rw [zero_add,f,pow_zero,mul_one,dist_comm,dist_eq_norm] at q
  exact q.trans_eq (by ring)

end ANNS.ChapterIII.Bumping.Runge
