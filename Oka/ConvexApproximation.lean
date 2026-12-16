module

public import Oka.ConvexExhaustion

/-! Runge approximation on holomorphically convex spaces, including a bound in any given ambient window. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A) (H : Convex A)
include a H

theorem approximate (hk : IsCompact K) (hu : A.hull K ⊆ U) {s : X → ℂ} (hs : Hol A U s)
    {r : ℝ} (hr : 0 < r) :
    ∃ t : A.Global, ∀ x ∈ K, ‖A.val t x - s x‖ ≤ r := by
  obtain ⟨E,rfl,h⟩ := chain a H hk hu
  obtain ⟨t,ht⟩ := E.approximate hs hr
  exact ⟨t,fun _ hx => ht.bound (h hx)⟩

theorem approximate_in (P : Window A) (hk : IsCompact K) (hu : A.hull K ⊆ U)
    (i : (P.outer : Set X) ⊆ K) {s : X → ℂ} (hs : Hol A U s) {r : ℝ} (hr : 0 < r) :
    ∃ t : A.Global, P.Lift (fun x => A.val t x - s x) r := by
  obtain ⟨E,rfl,h⟩ := chain a H hk hu
  obtain ⟨C,hC,d⟩ := P.transfer (E.P 0) (i.trans h)
  obtain ⟨t,ht⟩ := E.approximate hs (div_pos hr hC)
  exact ⟨t,(d _ _ (by positivity) ht).mono (mul_div_cancel₀ _ hC.ne').le⟩

omit a H in
def Same (A : Functions X) (x y : X) := ∀ s : A.Global, A.val s x = A.val s y

omit a H [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem Same.hull {y : X} (h : Same A x y) (hx : x ∈ K) : y ∈ A.hull K := by
  intro s r d
  rw [← h s]
  exact d x hx

theorem local_equality {y : X} (hk : IsCompact K) (hu : A.hull K ⊆ U) (hx : x ∈ K)
    (e : Same A x y) {s : X → ℂ} (hs : Hol A U s) : s x = s y := by
  by_contra hn
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨t,ht⟩ := approximate a H (H K hk) (by rw [hull_hull]; exact hu) hs
    (show 0 < ‖s x - s y‖/3 from by positivity)
  have h1 := ht x (A.sub_hull K hx)
  have h2 := ht y (e.hull hx)
  rw [e t,norm_sub_rev] at h1
  have h := dist_triangle (s x) (A.val t y) (s y)
  simp only [dist_eq_norm] at h
  linarith
end Oka.Grauert.Convexity
