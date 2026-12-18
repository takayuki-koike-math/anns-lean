module

public import Oka.LocalDimensionSeparated

/-! Dimension bounds for proper images and jumping sets of arbitrary locally analytic spaces, using the quotient sheaf of the analytic set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {q d n k : ℕ}

variable (a : Atlas A) (b : Atlas B) (g : Map A B f) (e : AnalyticSubset A E)
  (h : IsProperMap (fun x : E => f x.val))
  (s : ∀ y : Y, (E ∩ Fiber f y).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z)))
include a b g e h s

theorem estimate (q : ℕ) (y : Y) : Estimate A B f E q y := by
  have r : SeparatedOnSupport f (Remmert.QuotientSheaf A E) := by
    unfold SeparatedOnSupport
    rw [Remmert.quotient_support,e.closed.closure_eq]
    exact s
  have l := (control (liftReduced g) a b (Remmert.support_proper A e.closed h)
    (a.quotient_coherent e) r q y).1
  rwa [Remmert.quotient_support,e.closed.closure_eq] at l

theorem jump_bound (v : Bounded A E (n+q)) : Bounded B (jump A f E q) n := by
  intro y hy
  obtain ⟨x,hx,_,k⟩ := estimate a b g e h s q y hy
  obtain ⟨d,r⟩ := localDim_finite b hy
  have t := k.trans (v x hx.1)
  rw [r,← Nat.cast_add,Nat.cast_le] at t
  rw [r,Nat.cast_le]
  omega

theorem local_image (hy : y ∈ f '' E) :
    ∃ x ∈ E, f x = y ∧ localDim B (f '' E) y ≤ localDim A E x := by
  rw [← jump_zero a] at hy ⊢
  obtain ⟨x,l,w,t⟩ := estimate a b g e h s 0 y hy
  rw [Nat.cast_zero,add_zero] at t
  exact ⟨x,l.1,w,t⟩

theorem image_bound (v : Bounded A E n) : Bounded B (f '' E) n := by
  rw [← jump_zero a]
  exact jump_bound a b g e h s v
end Oka.Grauert.LocalDimension
