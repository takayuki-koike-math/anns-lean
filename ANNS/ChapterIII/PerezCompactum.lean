module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Topology.Connected.Basic

/-! # ANNS III.3.17. Admissibility and Siegel compacta

One partial homeomorphism specifies both branches. Analyticity is required
near the indicated sets. The source and target need not be equal.
-/

@[expose] public section
noncomputable section

open Function Set Filter Metric
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

/-- A germ at a fixed point represented on neighborhoods of a given set.
The chosen inverse is the inverse of the same local biholomorphism. -/
structure Branches (f : OpenPartialHomeomorph ℂ ℂ) (S : Set ℂ) : Prop where
  fixed : f 0 = 0
  source : S ⊆ f.source
  target : S ⊆ f.target
  regular : AnalyticOnNhd ℂ f S
  inverse : AnalyticOnNhd ℂ f.symm S

/-- An admissible domain, with its boundary presented as a Jordan curve. -/
structure Admissible (f : OpenPartialHomeomorph ℂ ℂ) (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  connected : IsConnected U
  bounded : Bornology.IsBounded U
  zero : 0 ∈ U
  jordan : ∃ γ : Circle → ℂ, Continuous γ ∧ Injective γ ∧ range γ = frontier U
  branches : Branches f (closure U)

/-- Fullness of a compact plane set. -/
def Full (K : Set ℂ) : Prop := IsConnected Kᶜ

/-- Add all bounded connected components of the complement. -/
def fill (K : Set ℂ) : Set ℂ :=
  K ∪ {z | z ∈ Kᶜ ∧ Bornology.IsBounded (connectedComponentIn Kᶜ z)}

/-- The invariant compactum uses the specified inverse branch, not the
full preimage of a set under an extension of the germ. -/
structure SiegelCompactum (f : OpenPartialHomeomorph ℂ ℂ) (K : Set ℂ) : Prop where
  compact : IsCompact K
  connected : IsConnected K
  full : Full K
  zero : 0 ∈ K
  nontrivial : K.Nontrivial
  branches : Branches f K
  invariant : f '' K = K

namespace SiegelCompactum

variable {f : OpenPartialHomeomorph ℂ ℂ} {K : Set ℂ} (h : SiegelCompactum f K)

include h in
theorem inverse_invariant : f.symm '' K = K := by
  calc
    f.symm '' K = f.symm '' (f '' K) := by rw [h.invariant]
    _ = K := by rw [image_image]; exact (image_congr (fun _ hx => f.left_inv
      (h.branches.source hx))).trans (image_id K)

include h in
theorem mem_image_iff {x : ℂ} (hx : x ∈ f.source) : f x ∈ K ↔ x ∈ K := by
  constructor
  · intro ht
    rw [← h.invariant] at ht
    obtain ⟨y, hy, e⟩ := ht
    exact f.injOn (h.branches.source hy) hx e ▸ hy
  · exact fun ht => h.invariant ▸ (mem_image_of_mem f ht : f x ∈ f '' K)

/-- Two-sided iteration on K can use integer powers of this homeomorphism. -/
def action (h : SiegelCompactum f K) : K ≃ₜ K :=
  f.homeomorphOfImageSubsetSource h.branches.source h.invariant

theorem action_apply (x : K) : (h.action x).val = f x.val := rfl

theorem action_symm_apply (x : K) : (h.action.symm x).val = f.symm x.val := rfl

end SiegelCompactum
end ANNS.ChapterIII.Dynamics.Perez
