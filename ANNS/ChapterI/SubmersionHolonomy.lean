module

public import ANNS.ChapterI.SubmersionPlaqueCharts
public import ANNS.ChapterI.TransverseCoordinateChain
public import ANNS.ChapterI.PathSubdivision

/-! # I.8.67. Every loop in a submersion leaf has identity holonomy -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothSlices

open scoped unitInterval

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N}

variable (P : ∀ p, Projection E F f p) {x : M} (γ : Path x x)

/-- The starting and returning chart are the same. The subdivision can be chosen
with the stronger two-segment overlap condition of I.7.30. -/
structure Itinerary (n : ℕ) (t : ℕ → I) (j : ℕ → M) : Prop where
  positive : 0<n
  start : t 0=0
  finish : t (n+1)=1
  strict : ∀ k ≤ n,t k < t (k+1)
  closed : j n=j 0
  segment : ∀ k ≤ n,MapsTo γ (Icc (t k) (t (k+1))) (P (j k)).box.source

theorem itinerary_exists (a : M) (ha : x ∈ (P a).box.source) :
    ∃ n t j, Itinerary P γ n t j ∧ j 0=a := by
  obtain ⟨n,t,j,hn,h₀,h₁,hlt,hj,hj',hs,hl⟩ := PathSubdivision.loop_subdivision
    (fun p ↦ (P p).box.source) (fun p ↦ (P p).box.open_source) (fun z ↦ ⟨z,(P z).mem⟩) a ha γ
  refine ⟨n,t,j,⟨hn,h₀,h₁,hlt,hj'.trans hj.symm,?_⟩,hj⟩
  intro k hk
  rcases hk.eq_or_lt with he|hlt'
  · subst k; exact hl
  · exact (hs k hlt').mono_left (Icc_subset_Icc_right (hlt (k+1) hlt').le)

def holonomy {M N : Type*} [TopologicalSpace N] (f : M → N) (F : Type*) [NormedAddCommGroup F] [ChartedSpace F N]
    (j : ℕ → M) (n : ℕ) :=
  chain (fun k ↦ transverse F (f (j k))) n

theorem holonomy_identity {n : ℕ} {t : ℕ → I} {j : ℕ → M}
    (h : Itinerary P γ n t j) (hleaf : ∀ u,γ u ∈ leaf f x) :
    holonomy f F j n =ᶠ[𝓝 (transverse F (f (j 0)) (f x))] id := by
  refine closed_chain (fun k ↦ transverse F (f (j k))) n (f x) ?_ (by rw [h.closed])
  intro k hk
  have h₀ := h.segment k hk (show t k ∈ Icc (t k) (t (k+1)) from ⟨le_rfl,(h.strict k hk).le⟩)
  have hm : f (γ (t k)) ∈ (transverse F (f (j k))).source := (P (j k)).maps h₀
  rw [leaf_constant f x (hleaf (t k))] at hm
  exact hm

end ANNS.SmoothSlices
