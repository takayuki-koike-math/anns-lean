module

public import ANNS.ChapterI.SmoothingLimit
public import ANNS.ChapterI.SmoothingStep

/-! # I.8.12. A stage of the relative homotopy with its already smoothed regions. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.RelativeSmoothing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
local notation "C₀" => chartAt F

variable {ι : Type*}
    {f : M → N} {S : Set M} {G : Set (M × N)} {j : ι → ℕ}
    {B : ι → Set M} {n : ℕ} {H : unitInterval × M → N}


structure Ready (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E M] [ChartedSpace F N]
    (f : M → N) (S : Set M) (G : Set (M × N)) (j : ι → ℕ)
    (B : ι → Set M) (n : ℕ) (H : unitInterval × M → N) : Prop where
  cont : Continuous H
  zero : ∀ x,H (0,x)=f x
  fixed : ∀ t x,x ∈ S → H (t,x)=f x
  good : ∀ x,(x,H (1,x)) ∈ G
  stable : Stationary n H
  smooth : ∀ i,j i<n → ∀ x ∈ B i,ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (fun y ↦ H (1,y)) x

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    [T2Space M] [SigmaCompactSpace M]

theorem Ready.next (h : Ready E F f S G j B n H) (D : unitInterval × M → N)
    (hd : Continuous D) (he : ∀ x,D (0,x)=H (1,x))
    (hs : ∀ t x,x ∈ S → D (t,x)=H (1,x))
    (hg : ∀ x,(x,D (1,x)) ∈ G)
    (hm : ∀ i,j i<n+1 → ∀ x ∈ B i,ContMDiffAt J L ∞ (fun y ↦ D (1,y)) x) :
    Ready E F f S G j B (n+1) (join n H D) := by
  have h1 : ∀ x,join n H D (1,x)=D (1,x) := join_end n H D (clock_lt_one _).le
  refine ⟨join_continuous n H D h.cont hd h.stable he,?_,?_,?_,?_,?_⟩
  · intro x
    change (if (0:ℝ) ≤ clock n then H (0,x) else _) = f x
    rw [ite_eq_left (clock_nonneg n),h.zero]
  · exact fun t x hx ↦ (join_off n H D h.stable x (fun u ↦ hs u x hx) t).trans (h.fixed t x hx)
  · intro x
    rw [h1]
    exact hg x
  · exact fun t ht x ↦ (join_end n H D ht x).trans (h1 x).symm
  · rw [show (fun y ↦ join n H D (1,y))=(fun y ↦ D (1,y)) from funext h1]
    exact hm

theorem Ready.endpoint (h : Ready E F f S G j B n H) (hl : Extends E F f S) :
    Extends E F (fun y ↦ H (1,y)) S := by
  intro x hx
  obtain ⟨U,hu,g,hg,he⟩ := hl x hx
  exact ⟨U,hu,g,hg,fun y hy ↦ (he hy).trans (h.fixed _ _ hy.2).symm⟩

end ANNS.RelativeSmoothing
