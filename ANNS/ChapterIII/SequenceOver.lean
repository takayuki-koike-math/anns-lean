module

public import ANNS.ChapterIII.BlowupSequence

/-! # ANNS III.2.71. Properties of finite compositions and the locus where a map fails to be locally biholomorphic. -/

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

theorem Steps.over (a : Steps φ A n) (ha : AnalyticSubset R A) (hd : Dense Aᶜ) :
    Over φ A := by
  induction a with
  | iso h => exact h.enlarge ha hd (empty_subset _)
  | single b hz => exact b.over.enlarge ha hd hz
  | @comp R T S φ ψ A m n f g ihf ihg =>
    have hf := ihf ha hd
    exact (ihg (analytic_preimage ha φ) hf.dense).comp hf ha hd subset_rfl subset_rfl

theorem Steps.enlarge (a : Steps φ A n) (he : A ⊆ B) : Steps φ B n := by
  induction a with
  | iso h => exact .iso h
  | single b hz => exact .single b (hz.trans he)
  | comp _ _ ihf ihg => exact (ihf he).comp (ihg (preimage_mono he))

theorem Steps.zero (a : Steps φ A n) (hn : n = 0) : Over φ ∅ := by
  induction a with
  | iso h => exact h
  | single _ _ => exact False.elim (one_ne_zero hn)
  | comp _ _ ihf ihg =>
    obtain ⟨hm,hn⟩ := Nat.add_eq_zero_iff.mp hn
    exact (ihg hn).comp (ihf hm) (empty_analytic _) (by rw [compl_empty];exact dense_univ)
      subset_rfl (empty_subset _)

def ExceptionalLocus (φ : T ⟶ R) : Set T.space :=
  {y | ¬ ∃ (S : LocRingSpC) (i : S ⟶ T), LocallyRingedSpace.IsOpenImmersion i.val ∧
    y ∈ range i.val.base ∧ LocallyRingedSpace.IsOpenImmersion (i ≫ φ).val}

theorem away_exceptional (a : Away φ A) : ExceptionalLocus φ ⊆ φ.val.base ⁻¹' A := by
  obtain ⟨S,i,hi,he,hf⟩ := a
  intro y hy
  by_contra hn
  exact hy ⟨S,i,hi,he.ge hn,hf⟩

theorem exceptional_closed (φ : T ⟶ R) : IsClosed (ExceptionalLocus φ) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨S,i,hi,hy',hf⟩ := not_not.mp hy
  exact mem_of_superset (hi.base_open.isOpen_range.mem_nhds hy')
    (fun z hz h ↦ h ⟨S,i,hi,hz,hf⟩)

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
