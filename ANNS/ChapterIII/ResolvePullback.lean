module

public import ANNS.ChapterIII.DesingularizationInput

/-! # ANNS III.2.72. Resolving an extended ideal, and pushing the data back to a possibly singular base. -/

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

theorem resolve_through (s : Steps φ I.support m) (a : Over φ I.support)
    (b : LogResolution (extendIdeal φ I) ψ) : LogResolution I (ψ ≫ φ) := by
  obtain ⟨n,hn⟩ := b.steps
  rw [extend_support] at hn
  have p := b.principal
  have hs := p.normal
  rw [extend_support] at hs
  exact resolve_of_steps a.analytic a.downstairs b.smooth (s.comp hn)
    ⟨by rw [extend_comp];exact p.invertible,hs⟩

theorem conditions_after (a : Over φ I.support) (g : IsComplexManifold T) (hi : I.IsCoherent)
    (hc : IsCompact I.support) :
    (extendIdeal φ I).IsCoherent ∧ NonzeroOnComponents (extendIdeal φ I) ∧
      IsCompact (extendIdeal φ I).support ∧
      ∀ y, φ.val.base y ∉ I.support → (extendIdeal φ I).atPoint y = ⊤ := by
  refine ⟨extend_coherent φ a.source hi,nonzero_of_dense g ?_,?_,fun y hy ↦ ?_⟩
  · rw [extend_support,← preimage_compl]
    exact a.dense
  · rw [extend_support]
    exact a.proper.isCompact_preimage hc
  exact (extendIdeal φ I).off_support (by rw [extend_support];exact hy)

theorem refine_compact (bm : PrincipalizationWithGluing)
    (s : Steps φ I.support m) (a : Over φ I.support)
    (g : IsComplexManifold T) (hi : I.IsCoherent) (hc : IsCompact I.support) :
    ∃ (S : LocRingSpC) (ψ : S ⟶ T), LogResolution (extendIdeal φ I) ψ ∧
      LogResolution I (ψ ≫ φ) := by
  obtain ⟨hj,hn,hk,_⟩ := conditions_after a g hi hc
  obtain ⟨S,ψ,b⟩ := compact_support bm g hj hn hk
  exact ⟨S,ψ,b,resolve_through s a b⟩

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
