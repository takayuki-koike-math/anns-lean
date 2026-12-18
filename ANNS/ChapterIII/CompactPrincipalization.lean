module

public import ANNS.ChapterIII.PrincipalizationInput
public import ANNS.ChapterIII.ResolutionIdentity

/-! # ANNS III.2.71. Global statements when the nonunit locus is compact. No finiteness assertion at infinity. -/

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

theorem Near.global (b : Near I U) (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (ht : U = ⊤) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution I π := by
  obtain ⟨T,π,a⟩ := b
  have hs : Function.Surjective (inclusion R U).val.base := by
    intro x
    have hx : x ∈ U := by rw [ht];trivial
    exact ⟨⟨x,hx⟩,rfl⟩
  exact ⟨T,_,a.post_iso (analytic_support I hi.1) (hn.dense h hi.1) rfl
    (open_surjection (example_2_3_open h U) h _ hs)⟩

theorem compact_support (bm : PrincipalizationWithGluing)
    (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (hc : IsCompact I.support) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution I π := by
  obtain ⟨U,_,ht,b⟩ := bm h I hi hn I.support hc
  exact (b.resolve h hi hn).global h hi hn (ht subset_rfl)

theorem compact_resolution (bm : PrincipalizationInput)
    (h : IsComplexManifold R) [CompactSpace R.space] (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution I π := by
  obtain ⟨U,hu,b⟩ := bm.resolve h hi hn univ isCompact_univ
  exact b.global h hi hn (top_unique (fun _ _ ↦ hu (mem_univ _)))

theorem simple_case (h : IsComplexManifold R) (hi : Modules.Invertible I.asModule)
    (hn : Crossings.Simple R I.support) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution I π :=
  ⟨_,_,identity_resolution h hi hn⟩

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
