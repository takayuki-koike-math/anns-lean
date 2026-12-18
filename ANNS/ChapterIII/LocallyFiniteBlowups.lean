module

public import ANNS.ChapterIII.SequenceOver

/-! # ANNS III.2.72. A locally finite tower with explicit finite stages, composites and stabilization above compacta. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

open Reduction

/-- π : T ⟶ R agrees locally with the finite prefixes. Isomorphisms are allowed
as padding, so the same definition includes a finite sequence. -/
structure Tower (π : T ⟶ R) (A : Set R.space) where
  level : ℕ → LocRingSpC
  initial : ∀ n, level n ⟶ R
  edge : ∀ n, level (n+1) ⟶ level n
  tail : ∀ n, T ⟶ level n
  start : Over (initial 0) ∅
  next : ∀ n, initial (n+1) = edge n ≫ initial n
  stage : ∀ n, Over (edge n) ∅ ∨
    ∃ Z, Stage (edge n) Z ∧ Z ⊆ (initial n).val.base ⁻¹' A
  compatible : ∀ n, tail n = tail (n+1) ≫ edge n
  factor : ∀ n, π = tail n ≫ initial n
  finite : ∀ K : Set R.space, IsCompact K → ∀ᶠ n in atTop,
    ∃ B ⊆ (initial n).val.base ⁻¹' (A \ K), Over (tail n) B ∧ Over (edge n) B

namespace Tower

variable (b : Tower φ A)

theorem stages (n : ℕ) : ∃ k ≤ n, Steps (b.initial n) A k := by
  induction n with
  | zero => exact ⟨0,le_rfl,.iso b.start⟩
  | succ n ih =>
    obtain ⟨k,hk,s⟩ := ih
    rw [b.next n]
    rcases b.stage n with h | ⟨Z,h,hz⟩
    · exact ⟨k+0,by omega,s.comp (.iso h)⟩
    exact ⟨k+1,by omega,s.comp (.single h hz)⟩

theorem initial_over (ha : AnalyticSubset R A) (hd : Dense Aᶜ) (n : ℕ) :
    Over (b.initial n) A :=
  (b.stages n).choose_spec.2.over ha hd

include b in
theorem modification (ha : AnalyticSubset R A) (hd : Dense Aᶜ) : Over φ A := by
  obtain ⟨n,B,hb,ht,_⟩ := (b.finite ∅ isCompact_empty).exists
  rw [b.factor n]
  exact ht.comp (b.initial_over ha hd n) ha hd subset_rfl (hb.trans (preimage_mono sdiff_subset))

include b in
theorem compact (hc : IsCompact A) : ∃ m, Steps φ A m := by
  obtain ⟨n,B,hb,ht,_⟩ := (b.finite A hc).exists
  rw [sdiff_self,preimage_empty] at hb
  rw [Set.eq_empty_of_subset_empty hb] at ht
  obtain ⟨k,_,hk⟩ := b.stages n
  rw [b.factor n]
  exact ⟨k+0,hk.comp (.iso ht)⟩

end Tower

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
